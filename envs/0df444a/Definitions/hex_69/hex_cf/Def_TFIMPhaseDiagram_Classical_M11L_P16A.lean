-- Prove2me | Definitions.hex_69.hex_cf.Def_TFIMPhaseDiagram_Classical_M11L_P16A
-- name    : TFIMPhaseDiagram_Classical_M11L_P16A
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T20:24:33.368789+00:00
-- url     : https://prove2.me/theorems/69cfddf9-f684-5266-863c-bd05183f18ff
-- title:
--   Theorem 11 program verification, module P16A
-- statement:
--   Library module `P16A` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   A computational phase diagram for the transverse field Ising model, Theorem 11 (proof, pp. 10-11), Propositions 8, 15, 16 and Theorem 12

import Definitions.hex_68.hex_8f.Def_TFIMPhaseDiagram_Classical_annealing
import Theorems.hex_3a.hex_36.Thm_TFIMPhaseDiagram_Classical_prop_33

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.P16
open TFIMPhaseDiagram.Classical

section Tilt
variable {A : Type} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]

lemma exp_int (U : A → ℝ) (hU : Measurable U) (B : ℝ) (hB : ∀ x, |U x| ≤ B) :
    Integrable (fun x => Real.exp (U x)) ν := by
  refine Integrable.of_bound (Real.measurable_exp.comp hU).aestronglyMeasurable (Real.exp B)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans (hB x))

lemma exp_int_pos (U : A → ℝ) (hU : Measurable U) (B : ℝ) (hB : ∀ x, |U x| ≤ B) :
    0 < ∫ x, Real.exp (U x) ∂ν := by
  have h := integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos (U x)).le) (exp_int ν U hU B hB)
  rw [h]
  have : Function.support (fun x => Real.exp (U x)) = Set.univ := by
    ext x; simp [(Real.exp_pos _).ne']
  rw [this]; simp

lemma tilt_lintegral (U : A → ℝ) (hU : Measurable U) (B : ℝ) (hB : ∀ x, |U x| ≤ B) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (U x)) ∂ν = ENNReal.ofReal (∫ x, Real.exp (U x) ∂ν) :=
  (ofReal_integral_eq_lintegral_ofReal (exp_int ν U hU B hB)
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)).symm

lemma tilt_prob (U : A → ℝ) (hU : Measurable U) (B : ℝ) (hB : ∀ x, |U x| ≤ B) :
    IsProbabilityMeasure (tilt ν U) := by
  constructor
  unfold tilt
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    tilt_lintegral ν U hU B hB, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using exp_int_pos ν U hU B hB) ENNReal.ofReal_ne_top

lemma tilt_integral (U : A → ℝ) (hU : Measurable U) (B : ℝ) (hB : ∀ x, |U x| ≤ B)
    (f : A → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂(tilt ν U) = (∫ x, f x * Real.exp (U x) ∂ν) / ∫ x, Real.exp (U x) ∂ν := by
  unfold tilt
  rw [integral_smul_measure, tilt_lintegral ν U hU B hB,
    integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (exp_int_pos ν U hU B hB).le]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [div_eq_inv_mul]
  congr 1
  apply integral_congr_ae; filter_upwards with x; ring

end Tilt

section Stage
variable {A : Type} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
  (L : ℕ) (V : A → ℝ)

def Zf (lam : ℝ) : ℝ := ∫ x, Real.exp (lam * V x) ∂ν
def stageM (i : ℕ) : Measure A := tilt ν (fun x => ((i : ℝ) / (L : ℝ)) * V x)

variable {ν L V}

lemma bnd_scale (hV : ∀ x, |V x| ≤ (L : ℝ)) (c : ℝ) (hc : |c| ≤ 1) (x : A) : |c * V x| ≤ (L : ℝ) := by
  rw [abs_mul]; nlinarith [abs_nonneg (V x), abs_nonneg c, hV x]

lemma stage_prob (hL : 1 ≤ L) (hVm : Measurable V) (hV : ∀ x, |V x| ≤ (L : ℝ)) (i : ℕ) (hi : i ≤ L) :
    IsProbabilityMeasure (stageM ν L V i) := by
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  refine tilt_prob ν _ (measurable_const.mul hVm) L (fun x => bnd_scale hV _ ?_ x)
  rw [abs_of_nonneg (by positivity), div_le_one hL0]; exact_mod_cast hi

lemma stage_mean (hL : 1 ≤ L) (hVm : Measurable V) (hV : ∀ x, |V x| ≤ (L : ℝ)) (i : ℕ) (hi : i ≤ L) :
    ∫ x, Real.exp (V x / L) ∂(stageM ν L V i) = Zf ν V ((i + 1 : ℕ) / (L : ℝ)) / Zf ν V ((i : ℕ) / (L : ℝ)) := by
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have hc : |((i : ℝ) / (L : ℝ))| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one hL0]; exact_mod_cast hi
  unfold stageM Zf
  rw [tilt_integral ν (fun x => ((i : ℝ) / (L : ℝ)) * V x) (measurable_const.mul hVm) L
    (fun x => bnd_scale hV _ hc x) (fun x => Real.exp (V x / L))
    (Real.measurable_exp.comp (hVm.div_const _)) (Real.exp 1) (fun x => by
      rw [abs_of_pos (Real.exp_pos _)]; apply Real.exp_le_exp.2
      rw [div_le_one hL0]; exact (le_abs_self _).trans (hV x))]
  congr 1
  apply integral_congr_ae; filter_upwards with x
  rw [← Real.exp_add]; congr 1; push_cast; field_simp; ring

lemma Zf_pos (hL : 1 ≤ L) (hVm : Measurable V) (hV : ∀ x, |V x| ≤ (L : ℝ)) (c : ℝ) (hc : |c| ≤ 1) :
    0 < Zf ν V c :=
  exp_int_pos ν _ (measurable_const.mul hVm) L (fun x => bnd_scale hV c hc x)

lemma Zf_zero : Zf ν V 0 = 1 := by simp [Zf]

lemma telescope (f : ℕ → ℝ) (hf : ∀ i, f i ≠ 0) (n : ℕ) :
    ∏ i ∈ Finset.range n, f (i + 1) / f i = f n / f 0 := by
  induction n with
  | zero => simp [hf 0]
  | succ n ih => rw [Finset.prod_range_succ, ih]; field_simp [hf n]

lemma prod_stage_mean (hL : 1 ≤ L) (hVm : Measurable V) (hV : ∀ x, |V x| ≤ (L : ℝ)) :
    ∏ i : Fin L, ∫ x, Real.exp (V x / L) ∂(stageM ν L V i) = Zf ν V 1 := by
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  rw [Fin.prod_univ_eq_prod_range (fun i => ∫ x, Real.exp (V x / L) ∂(stageM ν L V i)) L]
  rw [Finset.prod_congr rfl (fun i hi => stage_mean hL hVm hV i (by rw [Finset.mem_range] at hi; omega))]
  set g : ℕ → ℝ := fun i => if i ≤ L then Zf ν V ((i : ℕ) / (L : ℝ)) else 1 with hg
  have hgne : ∀ i, g i ≠ 0 := by
    intro i; simp only [hg]; split_ifs with h
    · exact (Zf_pos hL hVm hV _ (by rw [abs_of_nonneg (by positivity), div_le_one hL0]; exact_mod_cast h)).ne'
    · norm_num
  have := telescope g hgne L
  have hp : ∏ i ∈ Finset.range L, Zf ν V ((i + 1 : ℕ) / (L : ℝ)) / Zf ν V ((i : ℕ) / (L : ℝ)) =
      ∏ i ∈ Finset.range L, g (i + 1) / g i := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [hg, if_pos (show i + 1 ≤ L by omega), if_pos (show i ≤ L by omega)]
  rw [hp, this]
  simp only [hg, le_refl, if_true, Nat.zero_le]
  rw [div_self hL0.ne', Nat.cast_zero, zero_div, Zf_zero, div_one]

end Stage

section Kant

lemma kantorovich {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Ω → ℝ)
    (hW : Measurable W) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hWa : ∀ ω, a ≤ W ω) (hWb : ∀ ω, W ω ≤ b) :
    (∫ ω, (W ω) ^ 2 ∂P) / (∫ ω, W ω ∂P) ^ 2 ≤ (a + b) ^ 2 / (4 * a * b) := by
  have hint : Integrable W P := Integrable.of_bound hW.aestronglyMeasurable b
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le ha (hWa ω))]; exact hWb ω)
  have hint2 : Integrable (fun ω => (W ω) ^ 2) P := Integrable.of_bound (hW.pow_const 2).aestronglyMeasurable (b ^ 2)
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_trans ha.le (hWa ω)) (hWb ω) 2)
  have hm : a ≤ ∫ ω, W ω ∂P := by
    calc a = ∫ _ω, a ∂P := by simp
      _ ≤ _ := integral_mono (integrable_const _) hint hWa
  have hpt : ∀ ω, (W ω) ^ 2 ≤ (a + b) * W ω - a * b := fun ω => by nlinarith [hWa ω, hWb ω]
  have h2 : ∫ ω, (W ω) ^ 2 ∂P ≤ (a + b) * (∫ ω, W ω ∂P) - a * b := by
    calc ∫ ω, (W ω) ^ 2 ∂P ≤ ∫ ω, ((a + b) * W ω - a * b) ∂P :=
          integral_mono hint2 ((hint.const_mul _).sub (integrable_const _)) hpt
      _ = (a + b) * (∫ ω, W ω ∂P) - a * b := by
          rw [integral_sub (hint.const_mul _) (integrable_const _), integral_const_mul]; simp
  set m := ∫ ω, W ω ∂P
  have hm0 : 0 < m := lt_of_lt_of_le ha hm
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  rw [div_le_div_iff₀ (pow_pos hm0 2) (by positivity)]
  have key : 0 ≤ ((a + b) * m - 2 * a * b) ^ 2 := sq_nonneg _
  nlinarith [mul_pos ha (lt_of_lt_of_le ha hab)]

end Kant

section Exact
variable {A : Type} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
  (L : ℕ) (V : A → ℝ)

def B0 : ℝ := (Real.exp (-1) + Real.exp 1) ^ 2 / (4 * Real.exp (-1) * Real.exp 1)
def eps1 (ε : ℝ) : ℝ := ε * Real.sqrt B0 / Real.exp 1

def Yr {m : ℕ} (ξ : Fin L × Fin m → A) : ℝ := ∏ i : Fin L, ((∑ j : Fin m, Real.exp (V (ξ (i, j)) / L)) / (m : ℝ))

variable {ν L V}

lemma exact_round_m (hL : 1 ≤ L) (hVm : Measurable V) (hV : ∀ x, |V x| ≤ (L : ℝ)) (ε : ℝ) (hε : 0 < ε ∧ ε < 1)
    (hε1 : 0 < eps1 ε ∧ eps1 ε < 1) (m : ℕ) (hm : ⌈16 * B0 * (L : ℝ) / (eps1 ε) ^ 2⌉₊ = m) :
    haveI : ∀ ij : Fin L × Fin m, IsProbabilityMeasure (stageM ν L V ij.1) :=
      fun ij => stage_prob hL hVm hV ij.1 ij.1.isLt.le
    3 / 4 ≤ (Measure.pi (fun ij : Fin L × Fin m => stageM ν L V ij.1)).real
      {ξ | (1 - eps1 ε) * Zf ν V 1 ≤ Yr L V ξ ∧ Yr L V ξ ≤ (1 + eps1 ε) * Zf ν V 1} := by
  subst hm
  haveI hP : ∀ i : Fin L, IsProbabilityMeasure (stageM ν L V i) := fun i => stage_prob hL hVm hV i i.isLt.le
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have hWb : ∀ x, Real.exp (-1) ≤ Real.exp (V x / L) ∧ Real.exp (V x / L) ≤ Real.exp 1 := by
    intro x
    have h1 := abs_le.1 (hV x)
    constructor <;> apply Real.exp_le_exp.2
    · rw [le_div_iff₀ hL0]; linarith
    · rw [div_le_iff₀ hL0]; linarith
  have hgm : Measurable (fun x => Real.exp (V x / L)) := Real.measurable_exp.comp (hVm.div_const _)
  have h33 := prop_33 (Measure.pi (fun i : Fin L => stageM ν L V i))
    (Measure.pi (fun ij : Fin L × Fin ⌈16 * B0 * (L : ℝ) / (eps1 ε) ^ 2⌉₊ => stageM ν L V ij.1)) L
    (fun i ω => Real.exp (V (ω i) / L))
    (fun i => hgm.comp (measurable_pi_apply i))
    (fun i => Filter.Eventually.of_forall fun ω => Real.exp_pos _)
    (fun i => Integrable.of_bound ((hgm.comp (measurable_pi_apply i)).pow_const 2).aestronglyMeasurable
      (Real.exp 1 ^ 2) (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (hWb _).2 2))
    (iIndepFun_pi (fun i => hgm.aemeasurable))
    B0 (eps1 ε) hε1
    (fun i => by
      have := kantorovich (Measure.pi (fun i : Fin L => stageM ν L V i)) (fun ω => Real.exp (V (ω i) / L))
        (hgm.comp (measurable_pi_apply i)) (Real.exp (-1)) (Real.exp 1) (Real.exp_pos _)
        (Real.exp_le_exp.2 (by norm_num)) (fun ω => (hWb _).1) (fun ω => (hWb _).2)
      simpa [B0] using this)
    (fun i j ξ => Real.exp (V (ξ (i, j)) / L))
    (iIndepFun_pi (fun ij => hgm.aemeasurable))
    (fun i j => by
      refine ⟨(hgm.comp (measurable_pi_apply _)).aemeasurable, (hgm.comp (measurable_pi_apply _)).aemeasurable, ?_⟩
      have e1 : (fun ξ : Fin L × Fin ⌈16 * B0 * (L : ℝ) / (eps1 ε) ^ 2⌉₊ → A => Real.exp (V (ξ (i, j)) / L)) =
          (fun x => Real.exp (V x / L)) ∘ (fun ξ => ξ (i, j)) := rfl
      have e2 : (fun ω : Fin L → A => Real.exp (V (ω i) / L)) = (fun x => Real.exp (V x / L)) ∘ (fun ω => ω i) := rfl
      rw [e1, e2, ← Measure.map_map hgm (measurable_pi_apply _), ← Measure.map_map hgm (measurable_pi_apply _),
        (measurePreserving_eval _ (i, j)).map_eq, (measurePreserving_eval _ i).map_eq])
  have hZ : ∫ ω, ∏ i, Real.exp (V (ω i) / L) ∂(Measure.pi (fun i : Fin L => stageM ν L V i)) = Zf ν V 1 := by
    rw [integral_fintype_prod_eq_prod (fun i x => Real.exp (V x / L)), prod_stage_mean hL hVm hV]
  simp only at h33
  rw [hZ] at h33
  exact h33

end Exact

section Consts

lemma B0_eq : B0 = ((Real.exp (-1) + Real.exp 1) / 2) ^ 2 := by
  unfold B0
  rw [mul_assoc, ← Real.exp_add]; norm_num; ring

lemma sqrtB0 : Real.sqrt B0 = (Real.exp (-1) + Real.exp 1) / 2 := by
  rw [B0_eq, Real.sqrt_sq (by positivity)]

lemma eps1_eq (ε : ℝ) : eps1 ε = ε * ((1 + Real.exp (-2)) / 2) := by
  unfold eps1; rw [sqrtB0]
  have h1 : Real.exp (-1) = Real.exp (-2) * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h1]; field_simp; ring

lemma eps1_bounds (ε : ℝ) (hε : 0 < ε ∧ ε < 1) : 0 < eps1 ε ∧ eps1 ε < 1 ∧ eps1 ε < ε := by
  rw [eps1_eq]
  have h2 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have h0 : 0 < Real.exp (-2) := Real.exp_pos _
  have h3 : 0 < (1 + Real.exp (-2)) / 2 := by linarith
  refine ⟨mul_pos hε.1 h3, ?_, ?_⟩ <;> nlinarith

lemma m_eq (L : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε < 1) :
    ⌈16 * B0 * (L : ℝ) / (eps1 ε) ^ 2⌉₊ = productSamples L ε := by
  unfold productSamples
  congr 1
  have hB : 0 < B0 := by rw [B0_eq]; positivity
  have he : (eps1 ε) ^ 2 = ε ^ 2 * B0 / Real.exp 1 ^ 2 := by
    unfold eps1; rw [div_pow, mul_pow, Real.sq_sqrt hB.le]
  rw [he, show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
  have hε0 : ε ≠ 0 := hε.1.ne'
  field_simp

end Consts

section TV
variable {A : Type} [MeasurableSpace A]

lemma tv_bdd (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    BddAbove {r | ∃ E : Set A, MeasurableSet E ∧ r = |μ.real E - ν.real E|} := by
  refine ⟨1, ?_⟩
  rintro r ⟨E, hE, rfl⟩
  rw [abs_le]
  have h1 := measureReal_le_one (μ := μ) (s := E)
  have h2 := measureReal_le_one (μ := ν) (s := E)
  constructor <;> linarith [measureReal_nonneg (μ := μ) (s := E), measureReal_nonneg (μ := ν) (s := E)]

lemma le_tv (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (E : Set A) (hE : MeasurableSet E) :
    |μ.real E - ν.real E| ≤ tv μ ν :=
  le_csSup (tv_bdd μ ν) ⟨E, hE, rfl⟩

lemma tv_nonneg (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : 0 ≤ tv μ ν :=
  (abs_nonneg _).trans (le_tv μ ν ∅ MeasurableSet.empty)

end TV

section TV2
variable {A : Type} [MeasurableSpace A]

lemma prod_real_symm {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ρ : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] (E : Set (X × Y)) (hE : MeasurableSet E) :
    (μ.prod ρ).real E = ∫ y, (μ.real ((fun x => (x, y)) ⁻¹' E)) ∂ρ := by
  rw [Measure.real, Measure.prod_apply_symm hE, ← integral_toReal]
  · rfl
  · exact (measurable_measure_prodMk_right hE).aemeasurable
  · exact Filter.Eventually.of_forall fun y => measure_lt_top _ _

lemma prod_real {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ρ : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] (E : Set (X × Y)) (hE : MeasurableSet E) :
    (μ.prod ρ).real E = ∫ x, (ρ.real (Prod.mk x ⁻¹' E)) ∂μ := by
  rw [Measure.real, Measure.prod_apply hE, ← integral_toReal]
  · rfl
  · exact (measurable_measure_prodMk_left hE).aemeasurable
  · exact Filter.Eventually.of_forall fun y => measure_lt_top _ _

lemma abs_int_le {X : Type} [MeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ] (f : X → ℝ)
    (hf : Measurable f) (c : ℝ) (hc : ∀ x, |f x| ≤ c) : |(∫ x, f x ∂ρ)| ≤ c := by
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ x, |f x| ∂ρ ≤ ∫ _x, c ∂ρ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) (integrable_const _)
          (Filter.Eventually.of_forall hc)
    _ = c := by simp

lemma pi_diff_fin : ∀ (n : ℕ) (μ ν : Fin n → Measure A) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (hν : ∀ i, IsProbabilityMeasure (ν i)) (E : Set (Fin n → A)), MeasurableSet E →
    |(Measure.pi μ).real E - (Measure.pi ν).real E| ≤ ∑ i, tv (μ i) (ν i) := by
  intro n
  induction n with
  | zero =>
    intro μ ν hμ hν E hE
    rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν]; simp
  | succ n ih =>
    intro μ ν hμ hν E hE
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A) (Fin.last n)
    have hmμ := measurePreserving_piFinSuccAbove μ (Fin.last n)
    have hmν := measurePreserving_piFinSuccAbove ν (Fin.last n)
    have hE' : MeasurableSet (e.symm ⁻¹' E) := e.symm.measurable hE
    have hpre : e ⁻¹' (e.symm ⁻¹' E) = E := by ext x; simp
    have h1 : (Measure.pi μ).real E = ((μ (Fin.last n)).prod (Measure.pi fun j => μ ((Fin.last n).succAbove j))).real
        (e.symm ⁻¹' E) := by
      rw [Measure.real, Measure.real, ← hmμ.measure_preimage hE'.nullMeasurableSet, hpre]
    have h2 : (Measure.pi ν).real E = ((ν (Fin.last n)).prod (Measure.pi fun j => ν ((Fin.last n).succAbove j))).real
        (e.symm ⁻¹' E) := by
      rw [Measure.real, Measure.real, ← hmν.measure_preimage hE'.nullMeasurableSet, hpre]
    set Rμ := Measure.pi fun j => μ ((Fin.last n).succAbove j)
    set Rν := Measure.pi fun j => ν ((Fin.last n).succAbove j)
    set F := e.symm ⁻¹' E
    -- triangle
    have t1 : |((μ (Fin.last n)).prod Rμ).real F - ((ν (Fin.last n)).prod Rμ).real F| ≤ tv (μ (Fin.last n)) (ν (Fin.last n)) := by
      rw [prod_real_symm _ _ F hE', prod_real_symm _ _ F hE', ← integral_sub]
      · apply abs_int_le
        · exact (measurable_measure_prodMk_right hE').ennreal_toReal.sub (measurable_measure_prodMk_right hE').ennreal_toReal
        · intro y; exact le_tv _ _ _ (measurable_prodMk_right hE')
      · exact Integrable.of_bound (measurable_measure_prodMk_right hE').ennreal_toReal.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
      · exact Integrable.of_bound (measurable_measure_prodMk_right hE').ennreal_toReal.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have t2 : |((ν (Fin.last n)).prod Rμ).real F - ((ν (Fin.last n)).prod Rν).real F| ≤
        ∑ j : Fin n, tv (μ ((Fin.last n).succAbove j)) (ν ((Fin.last n).succAbove j)) := by
      rw [prod_real _ _ F hE', prod_real _ _ F hE', ← integral_sub]
      · apply abs_int_le
        · exact (measurable_measure_prodMk_left hE').ennreal_toReal.sub (measurable_measure_prodMk_left hE').ennreal_toReal
        · intro x; exact ih _ _ (fun j => hμ _) (fun j => hν _) _ (measurable_prodMk_left hE')
      · exact Integrable.of_bound (measurable_measure_prodMk_left hE').ennreal_toReal.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
      · exact Integrable.of_bound (measurable_measure_prodMk_left hE').ennreal_toReal.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    rw [h1, h2, Fin.sum_univ_castSucc]
    simp only [Fin.succAbove_last] at t2
    calc _ ≤ |((μ (Fin.last n)).prod Rμ).real F - ((ν (Fin.last n)).prod Rμ).real F| +
          |((ν (Fin.last n)).prod Rμ).real F - ((ν (Fin.last n)).prod Rν).real F| := abs_sub_le _ _ _
      _ ≤ _ := by linarith

end TV2

section TV3
variable {A : Type} [MeasurableSpace A]

lemma pi_diff {ι : Type} [Fintype ι] [DecidableEq ι] (μ ν : ι → Measure A) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (hν : ∀ i, IsProbabilityMeasure (ν i)) (E : Set (ι → A)) (hE : MeasurableSet E) :
    |(Measure.pi μ).real E - (Measure.pi ν).real E| ≤ ∑ i, tv (μ i) (ν i) := by
  set e := (Fintype.equivFin ι).symm
  have hmμ := measurePreserving_piCongrLeft (α := fun _ : ι => A) (μ := μ) e
  have hmν := measurePreserving_piCongrLeft (α := fun _ : ι => A) (μ := ν) e
  set Φ := MeasurableEquiv.piCongrLeft (fun _ : ι => A) e
  have hE' : MeasurableSet (Φ ⁻¹' E) := Φ.measurable hE
  have h1 : (Measure.pi μ).real E = (Measure.pi fun j => μ (e j)).real (Φ ⁻¹' E) := by
    rw [Measure.real, Measure.real, hmμ.measure_preimage hE.nullMeasurableSet]
  have h2 : (Measure.pi ν).real E = (Measure.pi fun j => ν (e j)).real (Φ ⁻¹' E) := by
    rw [Measure.real, Measure.real, hmν.measure_preimage hE.nullMeasurableSet]
  rw [h1, h2]
  refine (pi_diff_fin _ (fun j => μ (e j)) (fun j => ν (e j)) (fun j => hμ _) (fun j => hν _) _ hE').trans
    (le_of_eq ?_)
  exact Equiv.sum_comp e (fun i => tv (μ i) (ν i))

end TV3

section Approx
variable {A : Type} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν] {L : ℕ} {V : A → ℝ}

lemma good_meas (ε : ℝ) (m : ℕ) (hVm : Measurable V) :
    MeasurableSet {ξ : Fin L × Fin m → A | (1 - eps1 ε) * Zf ν V 1 ≤ Yr L V ξ ∧ Yr L V ξ ≤ (1 + eps1 ε) * Zf ν V 1} := by
  have hY : Measurable (fun ξ : Fin L × Fin m → A => Yr L V ξ) := by
    unfold Yr
    apply Finset.measurable_prod; intro i _
    apply Measurable.div_const
    apply Finset.measurable_sum; intro j _
    exact Real.measurable_exp.comp ((hVm.comp (measurable_pi_apply _)).div_const _)
  exact (measurableSet_le measurable_const hY).inter (measurableSet_le hY measurable_const)

lemma approx_round (hL : 1 ≤ L) (hVm : Measurable V) (hV : ∀ x, |V x| ≤ (L : ℝ)) (ε : ℝ) (hε : 0 < ε ∧ ε < 1)
    (approx : Fin L → Measure A) (hap : ∀ i, IsProbabilityMeasure (approx i))
    (htv : ∀ i : Fin L, tv (approx i) (stageM ν L V i) ≤ 1 / (8 * (baseSamples L ε : ℝ))) :
    5 / 8 ≤ (Measure.pi (fun ij : Fin L × Fin (productSamples L ε) => approx ij.1)).real
      {ξ | (1 - eps1 ε) * Zf ν V 1 ≤ Yr L V ξ ∧ Yr L V ξ ≤ (1 + eps1 ε) * Zf ν V 1} := by
  have hb := eps1_bounds ε hε
  have hex := exact_round_m (ν := ν) hL hVm hV ε hε ⟨hb.1, hb.2.1⟩ _ (m_eq L ε hε)
  haveI : ∀ ij : Fin L × Fin (productSamples L ε), IsProbabilityMeasure (stageM ν L V ij.1) :=
    fun ij => stage_prob hL hVm hV ij.1 ij.1.isLt.le
  have hd := pi_diff (fun ij : Fin L × Fin (productSamples L ε) => approx ij.1)
    (fun ij => stageM ν L V ij.1) (fun ij => hap _) (fun ij => stage_prob hL hVm hV ij.1 ij.1.isLt.le) _
    (good_meas (ν := ν) ε _ hVm)
  have hsum : ∑ ij : Fin L × Fin (productSamples L ε), tv (approx ij.1) (stageM ν L V ij.1) ≤ 1 / 8 := by
    calc ∑ ij : Fin L × Fin (productSamples L ε), tv (approx ij.1) (stageM ν L V ij.1)
        ≤ ∑ _ij : Fin L × Fin (productSamples L ε), 1 / (8 * (baseSamples L ε : ℝ)) :=
          Finset.sum_le_sum fun ij _ => htv ij.1
      _ = 1 / 8 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
            nsmul_eq_mul]
          unfold baseSamples
          have hL0 : (0:ℝ) < L := by exact_mod_cast hL
          have hm : 0 < productSamples L ε := by
            unfold productSamples
            exact Nat.ceil_pos.2 (div_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos 2)) hL0) (pow_pos hε.1 2))
          have hm' : (0:ℝ) < productSamples L ε := by exact_mod_cast hm
          push_cast
          field_simp
  have := abs_le.1 (hd.trans hsum)
  linarith [this.1]

end Approx

section Hoeff
variable {X : Type} [MeasurableSpace X]

lemma rounds_hoeff (Pv : Measure X) [IsProbabilityMeasure Pv] (G : Set X) (hG : MeasurableSet G)
    (hp : 5 / 8 ≤ Pv.real G) (c r : ℕ) (hr : r = 2 * c + 1) (δ : ℝ) (hδ : 0 < δ)
    (hc : 16 * Real.log (1 / δ) ≤ c) :
    (Measure.pi (fun _ : Fin r => Pv)).real
      {ξ | (∑ ρ, G.indicator (fun _ => (1:ℝ)) (ξ ρ)) ≤ c} ≤ δ := by
  set Q := Measure.pi (fun _ : Fin r => Pv)
  set p := Pv.real G
  have hI : Measurable (G.indicator (fun _ => (1:ℝ))) := measurable_const.indicator hG
  set Y : Fin r → (Fin r → X) → ℝ := fun ρ ξ => -(G.indicator (fun _ => (1:ℝ)) (ξ ρ)) + p with hY
  have hindep : iIndepFun Y Q := by
    have := iIndepFun_pi (μ := fun _ : Fin r => Pv) (X := fun _ x => -(G.indicator (fun _ => (1:ℝ)) x) + p)
      (fun _ => (hI.neg.add_const _).aemeasurable)
    exact this
  have hmean : ∀ ρ, Q[fun ξ => -(G.indicator (fun _ => (1:ℝ)) (ξ ρ))] = -p := by
    intro ρ
    rw [integral_comp_eval (μ := fun _ : Fin r => Pv) (i := ρ) (f := fun x => -(G.indicator (fun _ => (1:ℝ)) x))
      hI.neg.aestronglyMeasurable, integral_neg, integral_indicator_const (1:ℝ) hG, smul_eq_mul, mul_one]
  have hsub : ∀ ρ ∈ Finset.univ, HasSubgaussianMGF (Y ρ) ((‖(0:ℝ) - (-1)‖₊ / 2) ^ 2) Q := by
    intro ρ _
    have h := hasSubgaussianMGF_of_mem_Icc (μ := Q) (X := fun ξ => -(G.indicator (fun _ => (1:ℝ)) (ξ ρ)))
      (a := -1) (b := 0) (hI.neg.comp (measurable_pi_apply ρ)).aemeasurable
      (Filter.Eventually.of_forall fun ξ => by
        simp only [Set.mem_Icc]
        by_cases h : ξ ρ ∈ G <;> simp [h])
    rw [hmean ρ] at h
    refine h.congr (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [hY]; ring
  have hr8 : (0:ℝ) ≤ r / 8 := by positivity
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsub hr8
  have hsubset : {ξ : Fin r → X | (∑ ρ, G.indicator (fun _ => (1:ℝ)) (ξ ρ)) ≤ c} ⊆
      {ξ | (r : ℝ) / 8 ≤ ∑ ρ ∈ Finset.univ, Y ρ ξ} := by
    intro ξ hξ
    simp only [Set.mem_setOf_eq] at hξ ⊢
    simp only [hY, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hrc : (r : ℝ) = 2 * c + 1 := by rw [hr]; push_cast; ring
    rw [hrc] at ⊢
    nlinarith
  refine (measureReal_mono hsubset (measure_ne_top _ _)).trans (hH.trans ?_)
  -- exp(-(r/8)^2/(2 * r * 1/4)) ≤ δ
  have hsumc : ((∑ _ρ : Fin r, (‖(0:ℝ) - (-1)‖₊ / 2) ^ 2 : NNReal) : ℝ) = r / 4 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have : ‖(0:ℝ) - (-1)‖ = 1 := by simp
    rw [this]; ring
  rw [hsumc]
  have hr0 : (0:ℝ) < r := by rw [hr]; positivity
  have e : -((r:ℝ) / 8) ^ 2 / (2 * ((r:ℝ) / 4)) = -((r:ℝ) / 32) := by field_simp; ring
  rw [e]
  have hlog : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
  have hrc : (2 * c : ℝ) ≤ r := by rw [hr]; push_cast; linarith
  calc Real.exp (-((r:ℝ) / 32)) ≤ Real.exp (Real.log δ) := Real.exp_le_exp.2 (by linarith)
    _ = δ := Real.exp_log hδ

end Hoeff

section Bucket

/-- prefix counts -/
def Fc {r : ℕ} (Bk : Fin r → ℕ) (b : ℕ) : ℕ := (Finset.univ.filter (fun ρ => Bk ρ ≤ b)).card
def ansB {r : ℕ} (Bk : Fin r → ℕ) (NB h : ℕ) : ℕ := ((Finset.range NB).filter (fun b => Fc Bk b < h)).card

lemma Fc_mono {r : ℕ} (Bk : Fin r → ℕ) {a b : ℕ} (hab : a ≤ b) : Fc Bk a ≤ Fc Bk b :=
  Finset.card_le_card (fun ρ hρ => by simp only [Finset.mem_filter] at hρ ⊢; exact ⟨hρ.1, hρ.2.trans hab⟩)

lemma ansB_spec {r : ℕ} (Bk : Fin r → ℕ) (NB h : ℕ) (hB : ∀ ρ, Bk ρ < NB) (hh : h ≤ r) :
    h ≤ Fc Bk (ansB Bk NB h) ∧ (∀ b < ansB Bk NB h, Fc Bk b < h) := by
  classical
  set S := (Finset.range NB).filter (fun b => Fc Bk b < h) with hS
  have hans : ansB Bk NB h = S.card := rfl
  rw [hans]
  have hseg : ∀ b, b ∈ S ↔ b < NB ∧ Fc Bk b < h := by intro b; simp [hS]
  rcases Nat.eq_zero_or_pos NB with h0 | h0
  · have hr : r = 0 := by
      rcases Nat.eq_zero_or_pos r with hr | hr
      · exact hr
      · exact absurd (hB ⟨0, hr⟩) (by omega)
    have hS0 : S = ∅ := by ext b; rw [hseg]; simp; omega
    rw [hS0]; simp; omega
  have hfull : Fc Bk (NB - 1) = r := by
    unfold Fc
    rw [Finset.filter_true_of_mem (fun ρ _ => by have := hB ρ; omega), Finset.card_univ, Fintype.card_fin]
  have hdown : ∀ a b, a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    rw [hseg] at hb ⊢
    exact ⟨by omega, lt_of_le_of_lt (Fc_mono Bk hab) hb.2⟩
  have hSeq : S = Finset.range S.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      rw [Finset.mem_range]
      by_contra hc
      push_neg at hc
      have hsub : Finset.range (S.card + 1) ⊆ S := fun a ha => hdown a b (by rw [Finset.mem_range] at ha; omega) hb
      have := Finset.card_le_card hsub
      simp at this
    · simp
  constructor
  · by_contra hc
    push_neg at hc
    have hlt : S.card < NB := by
      by_contra hn
      push_neg at hn
      have := Fc_mono Bk (show NB - 1 ≤ S.card by omega)
      omega
    have hmem : S.card ∈ S := (hseg _).2 ⟨hlt, hc⟩
    rw [hSeq] at hmem
    simp at hmem
  · intro b hb
    have : b ∈ S := by rw [hSeq]; simpa using hb
    exact ((hseg b).1 this).2

lemma pigeon {r : ℕ} (S T : Finset (Fin r)) (hST : r < S.card + T.card) : ∃ ρ, ρ ∈ S ∧ ρ ∈ T := by
  by_contra hc
  push_neg at hc
  have hd : Disjoint S T := Finset.disjoint_left.2 fun ρ h1 h2 => hc ρ h1 h2
  have := Finset.card_union_of_disjoint hd
  have h2 : (S ∪ T).card ≤ r := (Finset.card_le_univ _).trans (by simp)
  omega

end Bucket

section Bucket2

lemma out_bounds (r c : ℕ) (hr : r = 2 * c + 1) (Y : Fin r → ℝ) (L w Z e1 : ℝ) (hw : 0 < w) (hZ : 0 < Z)
    (he1 : e1 < 1) (hY : ∀ ρ, 0 < Y ρ) (hYL : ∀ ρ, 0 ≤ Real.log (Y ρ) + L) (NB : ℕ)
    (hB : ∀ ρ, ⌊(Real.log (Y ρ) + L) / w⌋₊ < NB)
    (hgood : c + 1 ≤ (Finset.univ.filter (fun ρ => (1 - e1) * Z ≤ Y ρ ∧ Y ρ ≤ (1 + e1) * Z)).card) :
    (1 - e1) * Z * Real.exp (-w) ≤
        Real.exp (w * (ansB (fun ρ => ⌊(Real.log (Y ρ) + L) / w⌋₊) NB (c + 1) : ℝ) - L) ∧
      Real.exp (w * (ansB (fun ρ => ⌊(Real.log (Y ρ) + L) / w⌋₊) NB (c + 1) : ℝ) - L) ≤ (1 + e1) * Z := by
  classical
  set Bk : Fin r → ℕ := fun ρ => ⌊(Real.log (Y ρ) + L) / w⌋₊ with hBk
  set ans := ansB Bk NB (c + 1) with hans
  obtain ⟨hs1, hs2⟩ := ansB_spec Bk NB (c + 1) hB (by omega)
  set Gd := Finset.univ.filter (fun ρ => (1 - e1) * Z ≤ Y ρ ∧ Y ρ ≤ (1 + e1) * Z)
  constructor
  · -- a good round with bucket ≤ ans
    have h1' : c + 1 ≤ (Finset.univ.filter (fun ρ => Bk ρ ≤ ans)).card := hs1
    obtain ⟨ρ, h1, h2⟩ := pigeon (Finset.univ.filter (fun ρ => Bk ρ ≤ ans)) Gd (by omega)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Gd] at h1 h2
    have hfl := Nat.lt_floor_add_one ((Real.log (Y ρ) + L) / w)
    have hb : ((Bk ρ : ℕ) : ℝ) ≤ ans := by exact_mod_cast h1
    have hlt : Real.log (Y ρ) + L < w * (ans + 1) := by
      rw [div_lt_iff₀ hw] at hfl
      have : ((⌊(Real.log (Y ρ) + L) / w⌋₊ : ℕ) : ℝ) + 1 ≤ ans + 1 := by linarith
      nlinarith
    have hpos : 0 < (1 - e1) * Z := mul_pos (by linarith) hZ
    have hlog : Real.log ((1 - e1) * Z) ≤ Real.log (Y ρ) := Real.log_le_log hpos h2.1
    calc (1 - e1) * Z * Real.exp (-w) = Real.exp (Real.log ((1 - e1) * Z) - w) := by
          rw [Real.exp_sub, Real.exp_log hpos, Real.exp_neg, div_eq_mul_inv]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · -- a good round with bucket ≥ ans
    have hcard : c + 1 ≤ (Finset.univ.filter (fun ρ => ans ≤ Bk ρ)).card := by
      rcases Nat.eq_zero_or_pos ans with h0 | h0
      · rw [h0, Finset.filter_true_of_mem (fun ρ _ => Nat.zero_le _), Finset.card_univ, Fintype.card_fin]; omega
      · have hlt := hs2 (ans - 1) (by omega)
        have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
          (p := fun ρ => Bk ρ ≤ ans - 1)
        have heq : Finset.univ.filter (fun ρ => ¬ Bk ρ ≤ ans - 1) = Finset.univ.filter (fun ρ => ans ≤ Bk ρ) := by
          ext ρ; simp; omega
        rw [heq, Finset.card_univ, Fintype.card_fin] at hsplit
        have hlt' : (Finset.univ.filter (fun ρ => Bk ρ ≤ ans - 1)).card < c + 1 := hlt
        omega
    obtain ⟨ρ, h1, h2⟩ := pigeon (Finset.univ.filter (fun ρ => ans ≤ Bk ρ)) Gd (by omega)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Gd] at h1 h2
    have hfl := Nat.floor_le (div_nonneg (hYL ρ) hw.le)
    have hb : (ans : ℝ) ≤ ((Bk ρ : ℕ) : ℝ) := by exact_mod_cast h1
    have hle : w * ans ≤ Real.log (Y ρ) + L := by
      have : w * ((Bk ρ : ℕ) : ℝ) ≤ Real.log (Y ρ) + L := by
        rw [le_div_iff₀ hw] at hfl; linarith
      nlinarith
    calc Real.exp (w * ans - L) ≤ Real.exp (Real.log (Y ρ)) := Real.exp_le_exp.2 (by linarith)
      _ = Y ρ := Real.exp_log (hY ρ)
      _ ≤ _ := h2.2

end Bucket2

section Joint
variable {A : Type} [MeasurableSpace A] {L : ℕ}

def box_fss {B : Type} [Fintype B] (μ : Measure (B → A)) [IsProbabilityMeasure μ] :
    μ.FiniteSpanningSetsIn (Set.pi Set.univ '' Set.pi Set.univ fun _ : B => {s : Set A | MeasurableSet s}) :=
  ⟨fun _ => Set.univ, fun _ => ⟨fun _ => Set.univ, fun _ _ => MeasurableSet.univ, Set.pi_univ _⟩,
    fun _ => measure_lt_top _ _, Set.iUnion_const _⟩

lemma joint_law {m r : ℕ} (approx : Fin L → Measure A) (hap : ∀ i, IsProbabilityMeasure (approx i))
    (T : Fin r → Fin L × Fin m → ℕ) (hT : ∀ a b c d, T a b = T c d → a = c ∧ b = d) :
    (oracleTapeLaw approx).map (fun ω => fun ρ (ij : Fin L × Fin m) => ω (T ρ ij) ij.1) =
      Measure.pi (fun _ : Fin r => Measure.pi (fun ij : Fin L × Fin m => approx ij.1)) := by
  classical
  have hmeas : Measurable (fun (ω : ℕ → Fin L → A) => fun ρ (ij : Fin L × Fin m) => ω (T ρ ij) ij.1) := by
    apply measurable_pi_lambda; intro ρ
    apply measurable_pi_lambda; intro ij
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  symm
  apply Measure.pi_eq_generateFrom (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun ρ => box_fss _)
  intro s hs
  choose t ht hst using hs
  -- the preimage is a cylinder
  set Tim : Finset ℕ := Finset.univ.image (fun p : Fin r × (Fin L × Fin m) => T p.1 p.2) with hTim
  set Cyl : ℕ → Set (Fin L → A) := fun n => {v | ∀ p : Fin r × (Fin L × Fin m), T p.1 p.2 = n → v p.2.1 ∈ t p.1 p.2}
  have hpre : (fun (ω : ℕ → Fin L → A) => fun ρ (ij : Fin L × Fin m) => ω (T ρ ij) ij.1) ⁻¹' (Set.pi Set.univ s) =
      Set.pi (↑Tim) Cyl := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Cyl]
    constructor
    · intro h n hn p hp
      have := h p.1
      rw [← hst p.1] at this
      simp only [Set.mem_pi, Set.mem_univ, true_implies] at this
      rw [← hp]; exact this p.2
    · intro h ρ
      rw [← hst ρ]
      simp only [Set.mem_pi, Set.mem_univ, true_implies]
      intro ij
      have hn : T ρ ij ∈ (↑Tim : Set ℕ) := Finset.mem_coe.2 (Finset.mem_image.2 ⟨(ρ, ij), Finset.mem_univ _, rfl⟩)
      exact h _ hn (ρ, ij) rfl
  have hCyl : ∀ p : Fin r × (Fin L × Fin m), Cyl (T p.1 p.2) = (fun v : Fin L → A => v p.2.1) ⁻¹' t p.1 p.2 := by
    intro p; ext v
    simp only [Cyl, Set.mem_setOf_eq, Set.mem_preimage]
    constructor
    · intro h; exact h p rfl
    · intro h q hq
      obtain ⟨h1, h2⟩ := hT _ _ _ _ hq
      have hq' : q = p := Prod.ext h1 h2
      subst hq'; exact h
  have hCm : ∀ n ∈ Tim, MeasurableSet (Cyl n) := by
    intro n hn
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hn
    rw [hCyl p]; exact measurable_pi_apply _ (ht p.1 p.2 (Set.mem_univ _))
  have hI := Measure.infinitePi_pi (μ := fun _ : ℕ => Measure.pi approx) hCm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi fun ρ => by
    rw [← hst ρ]; exact MeasurableSet.univ_pi (fun ij => ht ρ ij (Set.mem_univ _))), hpre, oracleTapeLaw]
  erw [hI]
  rw [Finset.prod_image (fun p _ q _ h => Prod.ext (hT _ _ _ _ h).1 (hT _ _ _ _ h).2)]
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl; intro ρ _
  rw [← hst ρ, Measure.pi_pi]
  apply Finset.prod_congr rfl; intro ij _
  have hm : MeasurableSet (t ρ ij) := ht ρ ij (Set.mem_univ _)
  rw [hCyl (ρ, ij)]
  show (Measure.pi approx) ((fun v : Fin L → A => v ij.1) ⁻¹' t ρ ij) = _
  rw [← Measure.map_apply (measurable_pi_apply _) hm, (measurePreserving_eval _ ij.1).map_eq]

end Joint

section ProbMain
variable {A : Type} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν] {L : ℕ} {V : A → ℝ}

lemma eps_arith (ε : ℝ) (hε : 0 < ε ∧ ε < 1) : 1 - ε ≤ (1 - eps1 ε) * Real.exp (-(ε / 5)) := by
  rw [eps1_eq]
  have h2 : Real.exp (-2) ≤ 1 / 2 := by
    have := Real.add_one_le_exp (2:ℝ)
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  have he : 1 - ε / 5 ≤ Real.exp (-(ε / 5)) := by have := Real.add_one_le_exp (-(ε / 5)); linarith
  have h0 : 0 < Real.exp (-2) := Real.exp_pos _
  have ha : (1 + Real.exp (-2)) / 2 ≤ 3 / 4 := by linarith
  have ha0 : 0 ≤ (1 + Real.exp (-2)) / 2 := by positivity
  have hpos : 0 ≤ 1 - ε * ((1 + Real.exp (-2)) / 2) := by nlinarith
  have hp2 : 0 ≤ ε * ((1 + Real.exp (-2)) / 2) * (ε / 5) := mul_nonneg (mul_nonneg hε.1.le ha0) (by linarith)
  calc 1 - ε ≤ (1 - ε * ((1 + Real.exp (-2)) / 2)) * (1 - ε / 5) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left he hpos

lemma prob_main (hL : 1 ≤ L) (hVm : Measurable V) (hV : ∀ x, |V x| ≤ (L : ℝ)) (ε δ : ℝ)
    (hε : 0 < ε ∧ ε < 1) (hδ : 0 < δ ∧ δ < 1)
    (approx : Fin L → Measure A) (hap : ∀ i, IsProbabilityMeasure (approx i))
    (htv : ∀ i : Fin L, tv (approx i) (stageM ν L V i) ≤ 1 / (8 * (baseSamples L ε : ℝ)))
    (c r : ℕ) (hr : r = 2 * c + 1) (hc : 16 * Real.log (1 / δ) ≤ c)
    (T : Fin r → Fin L × Fin (productSamples L ε) → ℕ) (hT : ∀ a b c d, T a b = T c d → a = c ∧ b = d)
    (S : Set (ℕ → Fin L → A)) (hS : MeasurableSet S)
    (hgood : ∀ ω, c + 1 ≤ (Finset.univ.filter (fun ρ : Fin r =>
        (1 - eps1 ε) * Zf ν V 1 ≤ Yr L V (fun ij => ω (T ρ ij) ij.1) ∧
        Yr L V (fun ij => ω (T ρ ij) ij.1) ≤ (1 + eps1 ε) * Zf ν V 1)).card → ω ∈ S) :
    1 - δ ≤ (oracleTapeLaw approx).real S := by
  classical
  haveI := hap
  haveI : IsProbabilityMeasure (oracleTapeLaw approx) := by unfold oracleTapeLaw; infer_instance
  set G := {ξ : Fin L × Fin (productSamples L ε) → A | (1 - eps1 ε) * Zf ν V 1 ≤ Yr L V ξ ∧ Yr L V ξ ≤ (1 + eps1 ε) * Zf ν V 1}
  have hG : MeasurableSet G := good_meas ε _ hVm
  set Pv := Measure.pi (fun ij : Fin L × Fin (productSamples L ε) => approx ij.1)
  have hp : 5 / 8 ≤ Pv.real G := approx_round hL hVm hV ε hε approx hap htv
  have hH := rounds_hoeff Pv G hG hp c r hr δ hδ.1 hc
  set Ξ := fun (ω : ℕ → Fin L → A) => fun ρ (ij : Fin L × Fin (productSamples L ε)) => ω (T ρ ij) ij.1
  have hΞm : Measurable Ξ := by
    apply measurable_pi_lambda; intro ρ
    apply measurable_pi_lambda; intro ij
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hlaw := joint_law approx hap T hT
  set Bad := {ξ : Fin r → Fin L × Fin (productSamples L ε) → A | (∑ ρ, G.indicator (fun _ => (1:ℝ)) (ξ ρ)) ≤ c}
  have hBad : MeasurableSet Bad := by
    apply measurableSet_le _ measurable_const
    apply Finset.measurable_sum; intro ρ _
    exact (measurable_const.indicator hG).comp (measurable_pi_apply ρ)
  -- complement of S is inside the preimage of Bad
  have hsub : Sᶜ ⊆ Ξ ⁻¹' Bad := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Bad]
    by_contra hc'
    push_neg at hc'
    apply hω
    apply hgood
    have hsum : (∑ ρ, G.indicator (fun _ => (1:ℝ)) (Ξ ω ρ)) =
        ((Finset.univ.filter (fun ρ : Fin r => Ξ ω ρ ∈ G)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro ρ _
      by_cases h : Ξ ω ρ ∈ G <;> simp [h]
    rw [hsum] at hc'
    have : c < (Finset.univ.filter (fun ρ : Fin r => Ξ ω ρ ∈ G)).card := by exact_mod_cast hc'
    simpa [G, Ξ] using this
  have hmeasBad : (oracleTapeLaw approx).real (Ξ ⁻¹' Bad) ≤ δ := by
    rw [Measure.real, ← Measure.map_apply hΞm hBad, hlaw]; exact hH
  have hcompl : (oracleTapeLaw approx).real Sᶜ ≤ δ :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans hmeasBad
  rw [measureReal_compl hS] at hcompl
  simp at hcompl
  linarith

end ProbMain

end TFIMPhaseDiagram.Classical.P16


