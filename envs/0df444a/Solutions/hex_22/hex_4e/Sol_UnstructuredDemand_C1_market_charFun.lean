-- Prove2me | solution 1 for UnstructuredDemand.C1.market_charFun
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:49:14.11087+00:00
-- url     : https://prove2.me/submissions/7b9d5e74-c5ac-4d5d-a5ea-8a69b37bffc4

import Mathlib
import Definitions.hex_6f.hex_22.Def_UnstructuredDemand_Asymptotics
import Definitions.hex_81.hex_8e.Def_UnstructuredDemand_Case1
import Definitions.hex_f2.hex_c2.Def_UnstructuredDemand_Asymptotics_v2
import Definitions.hex_bb.hex_7c.Def_UnstructuredDemand_Case1Lin

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.longLine false

open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped ENNReal
namespace UnstructuredDemand.C1M
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
lemma norm_cexp_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I)‖ ≤ |a - b| := by
  have h : Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I) =
      Complex.exp ((b : ℂ) * I) * (Complex.exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)
lemma norm_cexp_ofReal_mul_I (a : ℝ) : ‖Complex.exp ((a : ℂ) * I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I a
/-- Dominated convergence to zero with a constant bound. -/
lemma tendsto_integral_zero_of_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : ℕ → Ω → ℂ) (hH : ∀ n, AEStronglyMeasurable (H n) μ) (C : ℝ)
    (hb : ∀ n w, ‖H n w‖ ≤ C) (hlim : ∀ w, Tendsto (fun n => H n w) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, H n w ∂μ) atTop (𝓝 0) := by
  have := tendsto_integral_of_dominated_convergence (fun _ => C) hH (integrable_const C)
    (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall hlim)
  simpa using this
/-- Factorization of an integral of a function of two independent random elements. -/
lemma integral_indep_factor (μ : Measure Ω) [IsProbabilityMeasure μ] {γ β : Type*}
    [MeasurableSpace γ] [MeasurableSpace β]
    (V : Ω → γ) (W : Ω → β) (hV : Measurable V) (hW : Measurable W) (hind : IndepFun V W μ)
    (F : γ → β → ℂ) (hF : Measurable (Function.uncurry F)) (C : ℝ) (hFb : ∀ a b, ‖F a b‖ ≤ C) :
    ∫ w, F (V w) (W w) ∂μ = ∫ w, (∫ w', F (V w) (W w') ∂μ) ∂μ := by
  have hmap := hind.map_prod_eq_prod_map_map hV.aemeasurable hW.aemeasurable
  have hG : StronglyMeasurable (fun a => ∫ b, Function.uncurry F (a, b) ∂(μ.map W)) :=
    hF.stronglyMeasurable.integral_prod_right'
  calc ∫ w, F (V w) (W w) ∂μ
      = ∫ p, Function.uncurry F p ∂(μ.map (fun w => (V w, W w))) := by
        rw [integral_map (by fun_prop) hF.aestronglyMeasurable]; rfl
    _ = ∫ p, Function.uncurry F p ∂((μ.map V).prod (μ.map W)) := by rw [hmap]
    _ = ∫ a, ∫ b, Function.uncurry F (a, b) ∂(μ.map W) ∂(μ.map V) := by
        refine integral_prod _ ?_
        exact Integrable.of_bound hF.aestronglyMeasurable C
          (Eventually.of_forall fun p => hFb p.1 p.2)
    _ = ∫ w, ∫ b, Function.uncurry F (V w, b) ∂(μ.map W) ∂μ := by
        rw [integral_map hV.aemeasurable hG.aestronglyMeasurable]
    _ = ∫ w, (∫ w', F (V w) (W w') ∂μ) ∂μ := by
        congr 1; funext w
        rw [integral_map hW.aemeasurable]
        · rfl
        · exact (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
/-- The i.i.d. CLT in characteristic-function form, with `n - τ` summands scaled by `√n`. -/
lemma clt_shift (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ)
    (hY : ∀ s, Measurable (Y s)) (hind : iIndepFun Y μ)
    (hid : ∀ s, IdentDistrib (Y s) (Y 0) μ μ) (h2 : MemLp (Y 0) 2 μ)
    (h0 : μ[Y 0] = 0) (τ : ℕ) (t : ℝ) :
    Tendsto (fun n : ℕ => ∫ w, Complex.exp
        (((t * ((Real.sqrt n)⁻¹ * ∑ s ∈ Finset.range (n - τ), Y s w)) : ℝ) * I) ∂μ)
      atTop (𝓝 ((Real.exp (-(t ^ 2 * Var[Y 0; μ]) / 2) : ℝ) : ℂ)) := by
  set φ := charFun (μ.map (Y 0)) with hφ
  have key : ∀ (n m : ℕ), ∫ w, Complex.exp
      (((t * ((Real.sqrt n)⁻¹ * ∑ s ∈ Finset.range m, Y s w)) : ℝ) * I) ∂μ =
      φ ((Real.sqrt n)⁻¹ * t) ^ m := by
    intro n m
    have hS : AEMeasurable (fun w => ∑ s ∈ Finset.range m, Y s w) μ :=
      (Finset.measurable_sum _ fun s _ => hY s).aemeasurable
    have e1 : ∫ w, Complex.exp
        (((t * ((Real.sqrt n)⁻¹ * ∑ s ∈ Finset.range m, Y s w)) : ℝ) * I) ∂μ =
        charFun (μ.map (fun w => ∑ s ∈ Finset.range m, Y s w)) ((Real.sqrt n)⁻¹ * t) := by
      rw [charFun_apply_real, integral_map hS (by fun_prop)]
      congr 1; funext w; congr 1; push_cast; ring
    rw [e1, (hind.restrict _).charFun_map_fun_finsetSum_eq_prod (fun i _ => (hY i).aemeasurable)]
    rw [Finset.prod_congr rfl (fun s _ => by rw [(hid s).map_eq]), Finset.prod_const,
      Finset.card_range, Pi.pow_apply]
  have hv : 0 ≤ Var[Y 0; μ] := variance_nonneg _ _
  have hclt : Tendsto (fun n : ℕ => φ ((Real.sqrt n)⁻¹ * t) ^ n) atTop
      (𝓝 ((Real.exp (-(t ^ 2 * Var[Y 0; μ]) / 2) : ℝ) : ℂ)) := by
    have hT := tendstoInDistribution_inv_sqrt_mul_sum_sub (P := μ)
      (P' := gaussianReal 0 Var[Y 0; μ].toNNReal) (Y := id) HasLaw.id h2 hind hid
    have h := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hT.tendsto) t
    simp only [ProbabilityMeasure.coe_mk, h0, mul_zero, sub_zero, Measure.map_id,
      charFun_gaussianReal] at h
    have e2 : ∀ n : ℕ, charFun (μ.map (fun ω => (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, Y k ω)) t
        = φ ((Real.sqrt n)⁻¹ * t) ^ n := fun n => charFun_inv_sqrt_mul_sum hind hid
    simp only [e2] at h
    convert h using 2
    rw [Real.coe_toNNReal _ hv]
    push_cast; ring_nf
  have hu : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ * t) atTop (𝓝 0) := by
    rw [← zero_mul t]
    exact .mul_const t (tendsto_inv_atTop_zero.comp <| Real.tendsto_sqrt_atTop.comp <|
      tendsto_natCast_atTop_atTop)
  have hφ1 : Tendsto (fun n : ℕ => φ ((Real.sqrt n)⁻¹ * t)) atTop (𝓝 1) := by
    have hc0 := ((continuous_charFun (μ := μ.map (Y 0))).tendsto 0).comp hu
    have : IsProbabilityMeasure (μ.map (Y 0)) := Measure.isProbabilityMeasure_map (hY 0).aemeasurable
    rw [charFun_zero, probReal_univ] at hc0
    rw [hφ]; exact hc0
  have hdiff : Tendsto (fun n : ℕ => φ ((Real.sqrt n)⁻¹ * t) ^ (n - τ) -
      φ ((Real.sqrt n)⁻¹ * t) ^ n) atTop (𝓝 0) := by
    have hτ : Tendsto (fun n : ℕ => 1 - φ ((Real.sqrt n)⁻¹ * t) ^ τ) atTop (𝓝 0) := by
      have := (hφ1.pow τ)
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub this
    rw [tendsto_zero_iff_norm_tendsto_zero] at hτ ⊢
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hτ
    filter_upwards [eventually_ge_atTop τ] with n hn
    have hle : ‖φ ((Real.sqrt n)⁻¹ * t)‖ ≤ 1 := by
      have : IsProbabilityMeasure (μ.map (Y 0)) :=
        Measure.isProbabilityMeasure_map (hY 0).aemeasurable
      exact norm_charFun_le_one _
    have : φ ((Real.sqrt n)⁻¹ * t) ^ (n - τ) - φ ((Real.sqrt n)⁻¹ * t) ^ n =
        φ ((Real.sqrt n)⁻¹ * t) ^ (n - τ) * (1 - φ ((Real.sqrt n)⁻¹ * t) ^ τ) := by
      have hp : φ ((Real.sqrt n)⁻¹ * t) ^ n =
          φ ((Real.sqrt n)⁻¹ * t) ^ (n - τ) * φ ((Real.sqrt n)⁻¹ * t) ^ τ := by
        rw [← pow_add, Nat.sub_add_cancel hn]
      rw [hp]; ring
    rw [this, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hle)
  have := hdiff.add hclt
  simp only [sub_add_cancel, zero_add] at this
  exact this.congr (fun n => (key n (n - τ)).symm)
end UnstructuredDemand.C1M
open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped ENNReal
namespace UnstructuredDemand.C1M
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dz dMarket : ℕ}
/-- The centred market summand at frozen weights `c`. -/
noncomputable def xi (kf : (Fin dMarket → ℝ) → ℝ) (mf : (Fin dMarket → ℝ) → Fin dz → ℝ)
    (κ0 : ℝ) (c : Fin dz → ℝ) (y : Fin dMarket → ℝ) : ℝ :=
  kf y - κ0 - ∑ j, c j * mf y j
lemma measurable_xi (kf : (Fin dMarket → ℝ) → ℝ) (mf : (Fin dMarket → ℝ) → Fin dz → ℝ)
    (hkf : Measurable kf) (hmf : Measurable mf) (κ0 : ℝ) :
    Measurable (fun p : (Fin dz → ℝ) × (Fin dMarket → ℝ) => xi kf mf κ0 p.1 p.2) := by
  unfold xi
  have h1 : ∀ j : Fin dz, Measurable (fun p : (Fin dz → ℝ) × (Fin dMarket → ℝ) => p.1 j * mf p.2 j) :=
    fun j => ((measurable_pi_apply j).comp measurable_fst).mul
      ((measurable_pi_apply j).comp (hmf.comp measurable_snd))
  exact ((hkf.comp measurable_snd).sub_const κ0).sub (Finset.measurable_sum _ fun j _ => h1 j)
/-- Mean and variance of the frozen summand. -/
lemma xi_moments (μ : Measure Ω) [IsProbabilityMeasure μ]
    (kf : (Fin dMarket → ℝ) → ℝ) (mf : (Fin dMarket → ℝ) → Fin dz → ℝ)
    (hkf : Measurable kf) (hmf : Measurable mf) (X0 : Ω → Fin dMarket → ℝ) (hX0 : Measurable X0)
    (hk2 : MemLp (fun w => kf (X0 w)) 2 μ) (hm2 : ∀ j, MemLp (fun w => mf (X0 w) j) 2 μ)
    (hm0 : ∀ j, ∫ w, mf (X0 w) j ∂μ = 0) (c : Fin dz → ℝ) :
    MemLp (fun w => xi kf mf (∫ w, kf (X0 w) ∂μ) c (X0 w)) 2 μ ∧
    ∫ w, xi kf mf (∫ w, kf (X0 w) ∂μ) c (X0 w) ∂μ = 0 ∧
    Var[fun w => xi kf mf (∫ w, kf (X0 w) ∂μ) c (X0 w); μ] =
      Var[fun w => kf (X0 w); μ] + ∑ j, c j * ∑ l, (∫ w, mf (X0 w) j * mf (X0 w) l ∂μ) * c l
        - 2 * ∑ j, c j * ∫ w, kf (X0 w) * mf (X0 w) j ∂μ := by
  set κ0 := ∫ w, kf (X0 w) ∂μ with hκ
  set a : Ω → ℝ := fun w => kf (X0 w) - κ0 with ha
  set b : Fin dz → Ω → ℝ := fun j w => mf (X0 w) j with hb
  have ha2 : MemLp a 2 μ := hk2.sub (memLp_const κ0)
  have hxi_eq : (fun w => xi kf mf κ0 c (X0 w)) = fun w => a w - ∑ j, c j * b j w := by
    funext w; simp [xi, ha, hb]
  have hmem : MemLp (fun w => xi kf mf κ0 c (X0 w)) 2 μ := by
    rw [hxi_eq]
    exact ha2.sub (memLp_finsetSum _ fun j _ => (hm2 j).const_mul (c j))
  have hint1 : ∀ j, Integrable (b j) μ := fun j => (hm2 j).integrable one_le_two
  have hk1 : Integrable (fun w => kf (X0 w)) μ := hk2.integrable one_le_two
  have hmean : ∫ w, xi kf mf κ0 c (X0 w) ∂μ = 0 := by
    rw [hxi_eq, integral_sub (ha2.integrable one_le_two)
      (integrable_finsetSum _ fun j _ => (hint1 j).const_mul (c j)),
      integral_finsetSum _ fun j _ => (hint1 j).const_mul (c j)]
    simp only [integral_const_mul, ha, hb, hm0, mul_zero, Finset.sum_const_zero, sub_zero]
    rw [integral_sub hk1 (integrable_const κ0)]
    simp [hκ]
  refine ⟨hmem, hmean, ?_⟩
  have hab : ∀ j, Integrable (fun w => a w * b j w) μ := fun j => ha2.integrable_mul (hm2 j)
  have hbb : ∀ j l, Integrable (fun w => b j w * b l w) μ := fun j l =>
    (hm2 j).integrable_mul (hm2 l)
  have hpt : ∀ w, (a w - ∑ j, c j * b j w) ^ 2 =
      a w ^ 2 - 2 * ∑ j, c j * (a w * b j w) + ∑ j, c j * ∑ l, (b j w * b l w) * c l := by
    intro w
    have e1 : 2 * a w * ∑ j, c j * b j w = 2 * ∑ j, c j * (a w * b j w) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : (∑ j, c j * b j w) ^ 2 = ∑ j, c j * ∑ l, (b j w * b l w) * c l := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [sub_sq, e1, e2]
  rw [variance_eq_integral hmem.aestronglyMeasurable.aemeasurable, hmean]
  simp only [sub_zero]
  have hxw : ∀ w, xi kf mf κ0 c (X0 w) = a w - ∑ j, c j * b j w := fun w => congrFun hxi_eq w
  simp only [hxw, hpt]
  have iA : Integrable (fun w => 2 * ∑ j, c j * (a w * b j w)) μ :=
    (integrable_finsetSum _ fun j _ => (hab j).const_mul (c j)).const_mul 2
  have iB : Integrable (fun w => ∑ j, c j * ∑ l, (b j w * b l w) * c l) μ :=
    integrable_finsetSum _ fun j _ =>
      (integrable_finsetSum _ fun l _ => (hbb j l).mul_const (c l)).const_mul (c j)
  have iS : Integrable (fun w => a w ^ 2 - 2 * ∑ j, c j * (a w * b j w)) μ :=
    ha2.integrable_sq.sub iA
  rw [integral_add iS iB, integral_sub ha2.integrable_sq iA,
    integral_const_mul, integral_finsetSum _ fun j _ => (hab j).const_mul (c j),
    integral_finsetSum _ fun j _ =>
      (integrable_finsetSum _ fun l _ => (hbb j l).mul_const (c l)).const_mul (c j)]
  have hvar : Var[fun w => kf (X0 w); μ] = ∫ w, a w ^ 2 ∂μ := by
    have hm : AEMeasurable (fun w => kf (X0 w)) μ := (hkf.comp hX0).aemeasurable
    rw [variance_eq_integral hm]
  have hK : ∀ j, ∫ w, a w * b j w ∂μ = ∫ w, kf (X0 w) * mf (X0 w) j ∂μ := by
    intro j
    have : (fun w => a w * b j w) = fun w => kf (X0 w) * mf (X0 w) j - κ0 * mf (X0 w) j := by
      funext w; simp [ha, hb]; ring
    have i1 : Integrable (fun w => kf (X0 w) * mf (X0 w) j) μ := hk2.integrable_mul (hm2 j)
    have i2 : Integrable (fun w => κ0 * mf (X0 w) j) μ := (hm2 j).integrable one_le_two |>.const_mul κ0
    rw [this, integral_sub i1 i2, integral_const_mul, hm0 j, mul_zero, sub_zero]
  rw [hvar]
  have e3 : ∑ j, ∫ w, c j * (a w * b j w) ∂μ = ∑ j, c j * ∫ w, kf (X0 w) * mf (X0 w) j ∂μ :=
    Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, hK]
  have e4 : ∑ j, ∫ w, c j * ∑ l, b j w * b l w * c l ∂μ =
      ∑ j, c j * ∑ l, (∫ w, mf (X0 w) j * mf (X0 w) l ∂μ) * c l := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun l _ => (hbb j l).mul_const (c l)]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [integral_mul_const]
  rw [e3, e4]; ring
end UnstructuredDemand.C1M
open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped ENNReal
namespace UnstructuredDemand.C1M
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dz dMarket : ℕ}
/-- Abstract market part: i.i.d. markets, frozen-weight CLT, asymptotic independence from
a σ-algebra `𝒢` independent of the markets with index `≥ τ`. -/
theorem market_core (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → (Fin dMarket → ℝ)) (hX : ∀ i, Measurable (X i)) (hXind : iIndepFun X μ)
    (hXid : ∀ i, IdentDistrib (X 0) (X i) μ μ)
    (kf : (Fin dMarket → ℝ) → ℝ) (mf : (Fin dMarket → ℝ) → Fin dz → ℝ)
    (hkf : Measurable kf) (hmf : Measurable mf)
    (hk2 : MemLp (fun w => kf (X 0 w)) 2 μ) (hm2 : ∀ j, MemLp (fun w => mf (X 0 w) j) 2 μ)
    (hm0 : ∀ j, ∫ w, mf (X 0 w) j ∂μ = 0) (τ : ℕ)
    (𝒢 : MeasurableSpace Ω) (h𝒢 : 𝒢 ≤ mΩ)
    (hInd : Indep 𝒢 (⨆ s : ℕ, MeasurableSpace.comap (X (τ + s)) inferInstance) μ)
    (c : Ω → Fin dz → ℝ) (hc : Measurable[𝒢] c) (t : ℝ)
    (Ψ : ℕ → Ω → ℂ) (hΨ : ∀ n, Measurable[𝒢] (Ψ n)) (hΨb : ∀ n w, ‖Ψ n w‖ ≤ 1) :
    Tendsto (fun n : ℕ =>
        (∫ w, Ψ n w * Complex.exp (((t * ((Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
          xi kf mf (∫ w, kf (X 0 w) ∂μ) (c w) (X i w)) : ℝ) : ℂ) * I) ∂μ) -
        ∫ w, Ψ n w * ((Real.exp (-(t ^ 2 *
          Var[fun w' => xi kf mf (∫ w, kf (X 0 w) ∂μ) (c w) (X 0 w'); μ]) / 2) : ℝ) : ℂ) ∂μ)
      atTop (𝓝 0) := by
  let _ : MeasurableSpace Ω := mΩ
  set κ0 := ∫ w, kf (X 0 w) ∂μ with hκ
  have hξ := measurable_xi kf mf hkf hmf κ0
  have hc' : Measurable c := hc.mono h𝒢 le_rfl
  have hΨ' : ∀ n, Measurable (Ψ n) := fun n => (hΨ n).mono h𝒢 le_rfl
  have hξc : ∀ i, Measurable (fun w => xi kf mf κ0 (c w) (X i w)) := fun i =>
    hξ.comp (hc'.prodMk (hX i))
  set v : (Fin dz → ℝ) → ℝ := fun c0 => Var[fun w' => xi kf mf κ0 c0 (X 0 w'); μ] with hv
  have hv0 : ∀ c0, 0 ≤ v c0 := fun c0 => variance_nonneg _ _
  set q : ℕ → (Fin dz → ℝ) → (ℕ → Fin dMarket → ℝ) → ℝ := fun n c0 x =>
    (Real.sqrt n)⁻¹ * ∑ s ∈ Finset.range (n - τ), xi kf mf κ0 c0 (x s) with hq
  have hqm : ∀ n, Measurable (fun p : (Fin dz → ℝ) × (ℕ → Fin dMarket → ℝ) => q n p.1 p.2) := by
    intro n
    refine Measurable.const_mul (Finset.measurable_sum _ fun s _ => ?_) _
    exact hξ.comp (measurable_fst.prodMk ((measurable_pi_apply s).comp measurable_snd))
  set W : Ω → (ℕ → Fin dMarket → ℝ) := fun w s => X (τ + s) w with hW
  have hWm' : Measurable[⨆ s : ℕ, MeasurableSpace.comap (X (τ + s)) inferInstance] W := by
    let _ : MeasurableSpace Ω := ⨆ s : ℕ, MeasurableSpace.comap (X (τ + s)) inferInstance
    refine measurable_pi_lambda _ fun s => ?_
    exact Measurable.of_comap_le (le_iSup (fun s : ℕ => MeasurableSpace.comap (X (τ + s))
      (inferInstance : MeasurableSpace (Fin dMarket → ℝ))) s)
  have hWm : Measurable W := measurable_pi_lambda _ fun s => hX (τ + s)
  set P : ℕ → Ω → ℝ := fun n w =>
    (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range (min n τ), xi kf mf κ0 (c w) (X i w) with hP
  have hsplit : ∀ (n : ℕ) w, (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, xi kf mf κ0 (c w) (X i w) =
      P n w + q n (c w) (W w) := by
    intro n w
    rcases le_total n τ with h | h
    · simp [hP, hq, min_eq_left h, Nat.sub_eq_zero_of_le h]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      simp only [hP, hq, hW, min_eq_right h, Nat.add_sub_cancel_left, Finset.sum_range_add,
        mul_add]
  have hPlim : ∀ w, Tendsto (fun n => P n w) atTop (𝓝 0) := by
    intro w
    have h0 : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ *
        ∑ i ∈ Finset.range τ, xi kf mf κ0 (c w) (X i w)) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp <| Real.tendsto_sqrt_atTop.comp <|
        tendsto_natCast_atTop_atTop).mul_const (∑ i ∈ Finset.range τ, xi kf mf κ0 (c w) (X i w))
      simpa using this
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop τ] with n hn
    simp [hP, min_eq_right hn]
  set ψ : ℕ → (Fin dz → ℝ) → ℂ := fun n c0 =>
    ∫ w', Complex.exp (((t * q n c0 (W w')) : ℝ) * I) ∂μ with hψ
  have hψlim : ∀ c0, Tendsto (fun n => ψ n c0) atTop
      (𝓝 ((Real.exp (-(t ^ 2 * v c0) / 2) : ℝ) : ℂ)) := by
    intro c0
    have hmem := (xi_moments μ kf mf hkf hmf (X 0) (hX 0) hk2 hm2 hm0 c0)
    set Y : ℕ → Ω → ℝ := fun s w => xi kf mf κ0 c0 (X (τ + s) w) with hY
    have hξ0 : Measurable (xi kf mf κ0 c0) := hξ.comp (measurable_const.prodMk measurable_id)
    have hidτ : ∀ s, IdentDistrib (X (τ + s)) (X 0) μ μ := fun s => (hXid (τ + s)).symm
    have hYid0 : IdentDistrib (Y 0) (fun w => xi kf mf κ0 c0 (X 0 w)) μ μ := (hidτ 0).comp hξ0
    have hYm : ∀ s, Measurable (Y s) := fun s => hξ0.comp (hX _)
    have hYind : iIndepFun Y μ := by
      have h1 := hXind.precomp (g := fun s : ℕ => τ + s) (fun a b h => by simpa using h)
      exact h1.comp (fun _ => xi kf mf κ0 c0) (fun _ => hξ0)
    have hYid : ∀ s, IdentDistrib (Y s) (Y 0) μ μ := fun s =>
      ((hidτ s).trans (hidτ 0).symm).comp hξ0
    have hY2 : MemLp (Y 0) 2 μ := hYid0.memLp_iff.2 hmem.1
    have hY0 : μ[Y 0] = 0 := by rw [hYid0.integral_eq]; exact hmem.2.1
    have := clt_shift μ Y hYm hYind hYid hY2 hY0 τ t
    rw [hYid0.variance_eq] at this
    exact this
  have hψm : ∀ n, Measurable (fun w => ψ n (c w)) := by
    intro n
    have hG : Measurable (fun p : (Fin dz → ℝ) × Ω =>
        Complex.exp (((t * q n p.1 (W p.2)) : ℝ) * I)) := by
      have h1 : Measurable (fun p : (Fin dz → ℝ) × Ω => q n p.1 (W p.2)) :=
        (hqm n).comp (f := fun p : (Fin dz → ℝ) × Ω => (p.1, W p.2))
          (measurable_fst.prodMk (hWm.comp measurable_snd))
      exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (h1.const_mul t)).mul_const I)
    exact (hG.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.comp hc'
  have hψb : ∀ n c0, ‖ψ n c0‖ ≤ 1 := by
    intro n c0
    calc ‖ψ n c0‖ ≤ 1 * μ.real Set.univ := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
          (f := fun w' => Complex.exp (((t * q n c0 (W w')) : ℝ) * I))
          (Eventually.of_forall fun w' => le_of_eq (norm_cexp_ofReal_mul_I _))
      _ = 1 := by simp
  have hEb : ∀ c0, ‖(((Real.exp (-(t ^ 2 * v c0) / 2)) : ℝ) : ℂ)‖ ≤ 1 := by
    intro c0
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.2
    have := hv0 c0; nlinarith [sq_nonneg t]
  have hLm : ∀ n : ℕ, Measurable (fun w => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
      xi kf mf κ0 (c w) (X i w)) := fun n =>
    Measurable.const_mul (Finset.measurable_sum _ fun i _ => hξc i) _
  have hqWm : ∀ n, Measurable (fun w => q n (c w) (W w)) := fun n =>
    (hqm n).comp (f := fun w => (c w, W w)) (hc'.prodMk hWm)
  have hvm : Measurable (fun w => v (c w)) := by
    have hpoly : ∀ c0, v c0 = Var[fun w => kf (X 0 w); μ] +
        ∑ j, c0 j * ∑ l, (∫ w, mf (X 0 w) j * mf (X 0 w) l ∂μ) * c0 l
          - 2 * ∑ j, c0 j * ∫ w, kf (X 0 w) * mf (X 0 w) j ∂μ := fun c0 =>
      (xi_moments μ kf mf hkf hmf (X 0) (hX 0) hk2 hm2 hm0 c0).2.2
    have : Measurable v := by
      have e : v = fun c0 => Var[fun w => kf (X 0 w); μ] +
          ∑ j, c0 j * ∑ l, (∫ w, mf (X 0 w) j * mf (X 0 w) l ∂μ) * c0 l
            - 2 * ∑ j, c0 j * ∫ w, kf (X 0 w) * mf (X 0 w) j ∂μ := funext hpoly
      rw [e]; fun_prop
    exact this.comp hc'
  have int_of : ∀ f : Ω → ℂ, Measurable f → (∀ w, ‖f w‖ ≤ 1) → Integrable f μ := fun f hf hb =>
    Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hb)
  have hbnd : ∀ (a b : ℂ), ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖a * b‖ ≤ 1 := fun a b ha hb => by
    rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  have hAB : Tendsto (fun n : ℕ =>
      (∫ w, Ψ n w * Complex.exp (((t * ((Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
          xi kf mf κ0 (c w) (X i w)) : ℝ) : ℂ) * I) ∂μ) -
        ∫ w, Ψ n w * Complex.exp (((t * q n (c w) (W w)) : ℝ) * I) ∂μ) atTop (𝓝 0) := by
    have e : ∀ n : ℕ, (∫ w, Ψ n w * Complex.exp (((t * ((Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
          xi kf mf κ0 (c w) (X i w)) : ℝ) : ℂ) * I) ∂μ) -
        ∫ w, Ψ n w * Complex.exp (((t * q n (c w) (W w)) : ℝ) * I) ∂μ =
        ∫ w, Ψ n w * (Complex.exp (((t * ((Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
          xi kf mf κ0 (c w) (X i w)) : ℝ) : ℂ) * I) -
          Complex.exp (((t * q n (c w) (W w)) : ℝ) * I)) ∂μ := by
      intro n
      rw [← integral_sub]
      · congr 1; funext w; ring
      · exact int_of _ (by fun_prop) fun w => hbnd _ _ (hΨb n w)
          (le_of_eq (norm_cexp_ofReal_mul_I _))
      · exact int_of _ (by fun_prop) fun w => hbnd _ _ (hΨb n w)
          (le_of_eq (norm_cexp_ofReal_mul_I _))
    simp only [e]
    refine tendsto_integral_zero_of_bound μ _ (fun n => (by fun_prop : Measurable _).aestronglyMeasurable) 2 ?_ ?_
    · intro n w
      rw [norm_mul]
      calc _ ≤ 1 * 2 := mul_le_mul (hΨb n w) ((norm_sub_le _ _).trans (by
              rw [norm_cexp_ofReal_mul_I, norm_cexp_ofReal_mul_I]; norm_num)) (norm_nonneg _)
              zero_le_one
        _ = 2 := one_mul 2
    · intro w
      have hl0 : Tendsto (fun n => |t| * |P n w|) atTop (𝓝 0) := by
        simpa using ((hPlim w).abs.const_mul |t|)
      refine squeeze_zero_norm (fun n => ?_) hl0
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hΨb n w)).trans ?_
      refine (norm_cexp_sub_le _ _).trans (le_of_eq ?_)
      rw [hsplit n w, ← mul_sub, add_sub_cancel_right, abs_mul]
  have hBC : ∀ n : ℕ, ∫ w, Ψ n w * Complex.exp (((t * q n (c w) (W w)) : ℝ) * I) ∂μ =
      ∫ w, Ψ n w * ψ n (c w) ∂μ := by
    intro n
    let tr : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 then z else 0
    have htr : Measurable tr := Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      measurable_id measurable_const
    have htrb : ∀ z, ‖tr z‖ ≤ 1 := fun z => by
      by_cases h : ‖z‖ ≤ 1 <;> simp [tr, h]
    have htrΨ : ∀ w, tr (Ψ n w) = Ψ n w := fun w => by simp [tr, hΨb n w]
    let F : ℂ × (Fin dz → ℝ) → (ℕ → Fin dMarket → ℝ) → ℂ := fun v x =>
      tr v.1 * Complex.exp (((t * q n v.2 x) : ℝ) * I)
    have hF : Measurable (Function.uncurry F) := by
      have h1 : Measurable (fun p : (ℂ × (Fin dz → ℝ)) × (ℕ → Fin dMarket → ℝ) => q n p.1.2 p.2) :=
        (hqm n).comp (f := fun p : (ℂ × (Fin dz → ℝ)) × (ℕ → Fin dMarket → ℝ) => (p.1.2, p.2))
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      have h2 : Measurable (fun p : (ℂ × (Fin dz → ℝ)) × (ℕ → Fin dMarket → ℝ) => tr p.1.1) :=
        htr.comp (f := fun p : (ℂ × (Fin dz → ℝ)) × (ℕ → Fin dMarket → ℝ) => p.1.1)
          (measurable_fst.comp measurable_fst)
      have h3 : Measurable (fun p : (ℂ × (Fin dz → ℝ)) × (ℕ → Fin dMarket → ℝ) =>
          Complex.exp (((t * q n p.1.2 p.2) : ℝ) * I)) :=
        Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (h1.const_mul t)).mul_const I)
      exact h2.mul h3
    have hV : Measurable[𝒢] (fun w => (Ψ n w, c w)) := (hΨ n).prodMk hc
    have hind : IndepFun (fun w => (Ψ n w, c w)) W μ := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hInd hV.comap_le) hWm'.comap_le
    have := integral_indep_factor μ (fun w => (Ψ n w, c w)) W (hV.mono h𝒢 le_rfl) hWm hind F hF 1
      (fun a b => hbnd _ _ (htrb _) (le_of_eq (norm_cexp_ofReal_mul_I _)))
    simp only [F, htrΨ] at this
    rw [this]
    congr 1; funext w
    rw [integral_const_mul]
  have hCD : Tendsto (fun n : ℕ => (∫ w, Ψ n w * ψ n (c w) ∂μ) -
      ∫ w, Ψ n w * ((Real.exp (-(t ^ 2 * v (c w)) / 2) : ℝ) : ℂ) ∂μ) atTop (𝓝 0) := by
    have hEm : Measurable (fun w => (((Real.exp (-(t ^ 2 * v (c w)) / 2)) : ℝ) : ℂ)) :=
      Complex.measurable_ofReal.comp (Real.measurable_exp.comp
        (((hvm.const_mul (t ^ 2)).neg).div_const 2))
    have e : ∀ n : ℕ, (∫ w, Ψ n w * ψ n (c w) ∂μ) -
        ∫ w, Ψ n w * ((Real.exp (-(t ^ 2 * v (c w)) / 2) : ℝ) : ℂ) ∂μ =
        ∫ w, Ψ n w * (ψ n (c w) - ((Real.exp (-(t ^ 2 * v (c w)) / 2) : ℝ) : ℂ)) ∂μ := by
      intro n
      rw [← integral_sub]
      · congr 1; funext w; ring
      · exact int_of _ ((hΨ' n).mul (hψm n)) fun w => hbnd _ _ (hΨb n w) (hψb n _)
      · exact int_of _ ((hΨ' n).mul hEm) fun w => hbnd _ _ (hΨb n w) (hEb _)
    simp only [e]
    refine tendsto_integral_zero_of_bound μ _
      (fun n => ((hΨ' n).mul ((hψm n).sub hEm)).aestronglyMeasurable) 2 ?_ ?_
    · intro n w
      rw [norm_mul]
      calc _ ≤ 1 * 2 := mul_le_mul (hΨb n w) ((norm_sub_le _ _).trans (by
              linarith [hψb n (c w), hEb (c w)])) (norm_nonneg _) zero_le_one
        _ = 2 := one_mul 2
    · intro w
      have h1 := (hψlim (c w)).sub (tendsto_const_nhds (x := (((Real.exp (-(t ^ 2 * v (c w)) / 2)) : ℝ) : ℂ)))
      rw [sub_self, tendsto_zero_iff_norm_tendsto_zero] at h1
      refine squeeze_zero_norm (fun n => ?_) h1
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hΨb n w)
  have := hAB.add hCD
  simp only [zero_add] at this
  refine this.congr (fun n => ?_)
  rw [hBC n]; ring
end UnstructuredDemand.C1M
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.C1
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
lemma memLp_two_of_env (μ : Measure Ω) [IsProbabilityMeasure μ] (f D : Ω → ℝ)
    (hf : AEStronglyMeasurable f μ) (hD : Integrable (fun w => Real.rpow |D w| 4) μ)
    (hb : ∀ᵐ w ∂μ, |f w| ≤ D w) : MemLp f 2 μ := by
  have hm : AEStronglyMeasurable (fun w => |D w|) μ := by
    have h1 := hD.aestronglyMeasurable
    have hc : Continuous (fun t : ℝ => Real.rpow t (4 : ℝ)⁻¹) :=
      Real.continuous_rpow_const (by norm_num)
    refine (hc.comp_aestronglyMeasurable h1).congr (Eventually.of_forall fun w => ?_)
    exact Real.rpow_rpow_inv (abs_nonneg _) (by norm_num)
  have h4 : MemLp (fun w => |D w|) (ENNReal.ofReal 4) μ := by
    rw [← integrable_norm_rpow_iff hm (by simp) ENNReal.ofReal_ne_top]
    refine hD.congr (Eventually.of_forall fun w => ?_)
    simp [abs_abs]
  have hf4 : MemLp f (ENNReal.ofReal 4) μ := by
    refine h4.of_le hf ?_
    filter_upwards [hb] with w hw
    simp only [Real.norm_eq_abs, abs_abs]
    exact hw.trans (le_abs_self _)
  refine hf4.mono_exponent ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
/-- (C2b) The market part is asymptotically independent of everything measurable with
respect to `ℳ ∨ σ(micro)`, with conditional Gaussian limit. -/
theorem market_charFun (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA1 : Case1Assumption1 E μ)
    (c : Ω → Vec dz) (hc : Measurable[E.conditioning] c) (t : ℝ)
    (Ψ : ℕ → Ω → ℂ)
    (hΨ : ∀ n, Measurable[E.conditioning ⊔
      ⨆ p : Fin τ × ℕ, MeasurableSpace.comap (E.microObs p.1 p.2) inferInstance] (Ψ n))
    (hΨb : ∀ n w, ‖Ψ n w‖ ≤ 1) :
    Tendsto (fun n => (∫ w, Ψ n w * Complex.exp (((t * marketLin E μ c n w : ℝ) : ℂ) * Complex.I) ∂μ) -
        ∫ w, Ψ n w * ((Real.exp (-(t ^ 2 * marketVar E μ (c w)) / 2) : ℝ) : ℂ) ∂μ)
      atTop (𝓝 0) := by
  obtain ⟨-, -, -, -, hγΓ, -, -, ⟨hXm, hXind, hXid, kFun, mFun, hfm, hrep⟩, hmean,
    ⟨dχ, χ, hχ, hcond⟩, hmicro, -, hIndep, -, -, -, ⟨N, -, hγN, -, ⟨Dk, hDk⟩, ⟨Dm, hDm⟩, -⟩,
    -⟩ := hA1
  set X := E.marketState with hXdef
  set kf : (Fin dMarket → ℝ) → ℝ := kFun E.γ0 with hkfdef
  set mf : (Fin dMarket → ℝ) → Fin dz → ℝ := mFun E.γ0 with hmfdef
  have hkf : Measurable kf := (hfm E.γ0 hγΓ).1
  have hmf : Measurable mf := (hfm E.γ0 hγΓ).2
  have hk : ∀ i w, E.marketK i E.γ0 w = kf (X i w) := fun i w => (hrep i E.γ0 w).1
  have hm : ∀ i w, E.aggregateMoment i E.γ0 w = mf (X i w) := fun i w => (hrep i E.γ0 w).2
  have hk2 : MemLp (fun w => kf (X 0 w)) 2 μ := by
    refine memLp_two_of_env μ _ (Dk 0) (hkf.comp (hXm 0)).aestronglyMeasurable (hDk 0).1 ?_
    filter_upwards [(hDk 0).2] with w hw
    have h := (hw.2.2 E.γ0 hγN).1
    simp only [pi_norm_const, Real.norm_eq_abs] at h
    rw [← hk 0 w]; exact h
  have hm2 : ∀ j, MemLp (fun w => mf (X 0 w) j) 2 μ := by
    intro j
    refine memLp_two_of_env μ _ (Dm 0)
      ((measurable_pi_apply j).comp (hmf.comp (hXm 0))).aestronglyMeasurable (hDm 0).1 ?_
    filter_upwards [(hDm 0).2] with w hw
    have h := (hw.2.2 E.γ0 hγN).1
    rw [← hm 0 w]
    exact (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (E.aggregateMoment 0 E.γ0 w) j :
      |E.aggregateMoment 0 E.γ0 w j| ≤ ‖E.aggregateMoment 0 E.γ0 w‖).trans h
  have hm0 : ∀ j, ∫ w, mf (X 0 w) j ∂μ = 0 := by
    intro j
    have := congrFun hmean j
    simp only [case1AggregateMean, Pi.zero_apply] at this
    simpa [hm] using this
  have hcle : E.conditioning ≤ mΩ := by
    rw [hcond]
    exact iSup_le fun t => (hχ.comp (hXm t)).comap_le
  have h𝒢 : E.conditioning ⊔
      ⨆ p : Fin τ × ℕ, MeasurableSpace.comap (E.microObs p.1 p.2) inferInstance ≤ mΩ :=
    sup_le hcle (iSup_le fun p => (hmicro p.1 p.2).comap_le)
  have core := UnstructuredDemand.C1M.market_core μ X hXm hXind hXid kf mf hkf hmf hk2 hm2 hm0 τ
    _ h𝒢 hIndep c (hc.mono le_sup_left le_rfl) t Ψ hΨ hΨb
  have hκ : case1Kappa0 E μ = ∫ w, kf (X 0 w) ∂μ := by
    simp only [case1Kappa0, hk]
  have eL : ∀ (n : ℕ) w, marketLin E μ c n w = (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
      UnstructuredDemand.C1M.xi kf mf (∫ w, kf (X 0 w) ∂μ) (c w) (X i w) := by
    intro n w
    have hs : ∑ i : Fin n, (E.marketK i E.γ0 w - case1Kappa0 E μ -
        dotProduct (c w) (E.aggregateMoment i E.γ0 w)) = ∑ i ∈ Finset.range n,
        UnstructuredDemand.C1M.xi kf mf (∫ w, kf (X 0 w) ∂μ) (c w) (X i w) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => E.marketK i E.γ0 w - case1Kappa0 E μ -
        dotProduct (c w) (E.aggregateMoment i E.γ0 w)) n]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [UnstructuredDemand.C1M.xi, hk, hm, hκ, dotProduct]
    unfold marketLin scalarMean
    rw [hs]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · have hn : (0 : ℝ) < n := by exact_mod_cast hpos
      have hsq : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn).ne'
      field_simp
  have eV : ∀ c0 : Vec dz, marketVar E μ c0 =
      Var[fun w' => UnstructuredDemand.C1M.xi kf mf (∫ w, kf (X 0 w) ∂μ) c0 (X 0 w'); μ] := by
    intro c0
    rw [(UnstructuredDemand.C1M.xi_moments μ kf mf hkf hmf (X 0) (hXm 0) hk2 hm2 hm0 c0).2.2]
    have hmean' : ∀ j, case1AggregateMean E μ j = 0 := fun j => congrFun hmean j
    have hvk : E.marketK 0 E.γ0 = fun w => kf (X 0 w) := funext fun w => hk 0 w
    unfold marketVar quadForm
    simp only [dotProduct, Matrix.mulVec, case1V, case1K, hmean', sub_zero, hvk, hm]
  simp only [eL, eV]
  exact core
end UnstructuredDemand.C1

open UnstructuredDemand UnstructuredDemand.C1


open MeasureTheory ProbabilityTheory Filter Topology


theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
    (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA1 : Case1Assumption1 E μ)
    (c : Ω → Vec dz) (hc : Measurable[E.conditioning] c) (t : ℝ)
    (Ψ : ℕ → Ω → ℂ)
    (hΨ : ∀ n, Measurable[E.conditioning ⊔
      ⨆ p : Fin τ × ℕ, MeasurableSpace.comap (E.microObs p.1 p.2) inferInstance] (Ψ n))
    (hΨb : ∀ n w, ‖Ψ n w‖ ≤ 1) :
    Tendsto (fun n => (∫ w, Ψ n w * Complex.exp (((t * marketLin E μ c n w : ℝ) : ℂ) * Complex.I) ∂μ) -
        ∫ w, Ψ n w * ((Real.exp (-(t ^ 2 * marketVar E μ (c w)) / 2) : ℝ) : ℂ) ∂μ)
      atTop (𝓝 0) := by
  exact UnstructuredDemand.C1.market_charFun (mΩ := mΩ) E μ hA1 c hc t Ψ hΨ hΨb


