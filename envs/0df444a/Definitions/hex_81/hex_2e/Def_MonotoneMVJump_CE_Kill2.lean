-- Prove2me | Definitions.hex_81.hex_2e.Def_MonotoneMVJump_CE_Kill2
-- name    : MonotoneMVJump_CE_Kill2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T04:59:12.667599+00:00
-- url     : https://prove2.me/theorems/812e63ef-6349-58c7-8360-f8107dc82774
-- title:
--   MMV admissibility forces a zero strategy
-- statement:
--   Let $(\pi,X)$ be MMV-admissible from $(x,0,0)$ in the counterexample market. Testing admissibility against the density $\mathcal E$ of the Doléans-Dade module gives $E[\sup_s|X_s|^2\,\mathcal E_1]<\infty$. Since $\mathcal E_1\ge S_1$ and $\sum_{\text{atoms}}\pi_u^2|p|^3\le4\sup_s|X_s|^2\,S_1$, the compensation formula yields
--   $$\Big(\int|p|^3\,d\nu\Big)\;E\int_0^1\pi_u^2\,du<\infty ,$$
--   and since $\int|p|^3d\nu=\infty$ this forces $E\int_0^1\pi_u^2\,du=0$.
--
--   **Formalization Note** This file is one module of a machine-checked counterexample to Theorem 9 of the source paper; the modules are chained by imports and the final module `Def_MonotoneMVJump_CE_Final` proves `MonotoneMVJump.Compare.CE.theorem_9_false`.
-- source:
--   Counterexample to Theorem 9 (p. 28) of Li, Liang, Pang, *Comparison Between Mean-Variance and Monotone Mean-Variance Preferences Under Jump Diffusion and Stochastic Factor Model*, https://arxiv.org/abs/2211.14473v2 (Definition 2 p. 7, Definition 3 p. 19, Assumption 1 p. 27, Theorem 9 p. 28)

import Mathlib
import Definitions.hex_6f.hex_94.Def_MonotoneMVJump_CE_Kill

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare.CE

open JacodTodorov10.LLN

variable {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} [IsProbabilityMeasure μp]
  (K : ℕ → Ωp → ℕ) (X : ℕ → ℕ → Ωp → ℝ≥0 × ℝ)

variable (hK : ∀ k, Measurable (K k)) (hX : ∀ k n, Measurable (X k n))

/-- a measurable enumeration of the atoms of `N00` -/
def E00 : Enum (N00 K X) where
  A := fun i ω => Aat X i ω.2.2
  act := fun i => (fun ω : Ω0 Ωp => ω.2.2) ⁻¹' (actR K i ∩ good K X)
  measA := fun i => (measurable_Aat K X hK hX i).comp (measurable_snd.comp measurable_snd)
  measAct := fun i => (measurable_snd.comp measurable_snd)
    ((measurableSet_actR K X hK hX i).inter (measurableSet_good K X hK hX))
  eq := fun _ => rfl
  inj := fun ω i j hi hj h => (enum0 K X hK hX).inj ω.2.2 i j hi hj h

omit [MeasurableSpace Ωp] in
/-- the predictable integrand `𝟙_{(0,1]}(u) π_u²` -/
noncomputable def fpi (π : ℝ≥0 → Ω0 Ωp → ℝ) : ℝ≥0 × Ω0 Ωp → ℝ≥0∞ :=
  (Set.Ioc (0 : ℝ≥0) 1 ×ˢ (Set.univ : Set (Ω0 Ωp))).indicator
    (fun q => ENNReal.ofReal (π q.1 q.2 ^ 2))

variable (hd : IsPoissonPointFamily K X mI μp)
include hK hX hd

lemma rep_ae {x : ℝ} {π Y : ℝ≥0 → Ω0 Ωp → ℝ} (hW : (M0 μp K X).IsWealth 0 x Zf π Y) (s : ℝ≥0)
    (hs : s ≤ 1) :
    ∀ᵐ ω ∂(P0 μp), Y s ω = Rep K X x π s ω ∧
      IntegrableOn (fun u : ℝ => π u.toNNReal ω) (Set.Icc 0 1) := by
  obtain ⟨_, _, J₁, J₂, hJ₁, hJ₂, hrep⟩ := hW
  have e1 : (fun u ω => if (0 : ℝ≥0) < u then π u ω * (M0 μp K X).σ (Zf u ω) else 0) =
      fun (_ : ℝ≥0) (_ : Ω0 Ωp) => (0 : ℝ) := by
    funext u ω; simp [M0, mkt]
  have e2 : (fun u (ω : Ω0 Ωp) => if (0 : ℝ≥0) < u then (fun (_ : ℝ≥0) (_ : Ω0 Ωp) => (0 : ℝ)) u ω
      else 0) = fun (_ : ℝ≥0) (_ : Ω0 Ωp) => (0 : ℝ) := by
    funext u ω; simp
  rw [e1] at hJ₁
  rw [e2] at hJ₂
  have a1 := ito_zero_ae (incHyp_W0 K X hK hX hd 0) hJ₁ s hs
  have a2 := ito_zero_ae (incHyp_W0 K X hK hX hd 0) hJ₁ 0 zero_le
  have a3 := ito_zero_ae (incHyp_W0 K X hK hX hd 1) hJ₂ s hs
  have a4 := ito_zero_ae (incHyp_W0 K X hK hX hd 1) hJ₂ 0 zero_le
  filter_upwards [hrep s zero_le hs, a1, a2, a3, a4] with ω h f1 f2 f3 f4
  obtain ⟨_, hint, _, heq⟩ := h
  have hdr : (fun u : ℝ => π u.toNNReal ω * ((M0 μp K X).μ (Zf u.toNNReal ω) - (M0 μp K X).r)) =
      fun u => -(π u.toNNReal ω) := by
    funext u; simp [M0, mkt]
  refine ⟨?_, ?_⟩
  · rw [heq, f1, f2, f3, f4, hdr, intervalIntegral.integral_neg]
    have hH : (fun (ω' : Ω0 Ωp) (u : ℝ≥0) (p : ℝ) => if (0 : ℝ≥0) < u then
        π u ω' * (M0 μp K X).γ (Zf u ω') p else 0)
        = fun ω' u p => if (0 : ℝ≥0) < u then π u ω' * |p| else 0 := rfl
    have g1 : (M0 μp K X).ν = nu := rfl
    have g2 : (M0 μp K X).N = N00 K X := rfl
    rw [hH, g1, g2, compSum_eval (N00 K X) (hfin00 K X), compSum_eval (N00 K X) (hfin00 K X),
      Fs00_zero]
    simp only [Rep, Pi.zero_apply, NNReal.coe_zero, Finset.sum_empty,
      intervalIntegral.integral_same, mul_zero, sub_zero]
    ring
  · rw [hdr] at hint
    have h2 : IntegrableOn (fun u : ℝ => π u.toNNReal ω)
        (Set.Icc ((0 : ℝ≥0) : ℝ) ((M0 μp K X).T : ℝ)) :=
      hint.neg.congr_fun (fun u _ => by simp) measurableSet_Icc
    simpa [M0, mkt] using h2


lemma measurable_fpi {π : ℝ≥0 → Ω0 Ωp → ℝ} (hπ : IsStronglyPredictable (M0 μp K X).filt π) :
    Measurable[(M0 μp K X).filt.predictable] (fpi π) := by
  have h1 : Measurable[(M0 μp K X).filt.predictable]
      (fun q : ℝ≥0 × Ω0 Ωp => ENNReal.ofReal (π q.1 q.2 ^ 2)) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).comp hπ.measurable
  exact h1.indicator (measurableSet_predictable_Ioc_prod 0 1 MeasurableSet.univ)

lemma bound_pw (x : ℝ) (π Y : ℝ≥0 → Ω0 Ωp → ℝ) (ω : Ω0 Ωp)
    (hrep : ∀ r : ℚ, (r : ℝ).toNNReal ≤ 1 → Y (r : ℝ).toNNReal ω = Rep K X x π (r : ℝ).toNNReal ω)
    (hint : IntegrableOn (fun u : ℝ => π u.toNNReal ω) (Set.Icc 0 1)) :
    ∑' j, ENNReal.ofReal (d j ^ 3) * ∑' i, ((E00 K X hK hX).act i ∩
        (fun ω => ((E00 K X hK hX).A i ω).2) ⁻¹' {d j}).indicator
        (fun ω => fpi π (((E00 K X hK hX).A i ω).1, ω)) ω
      ≤ 4 * (M0 μp K X).supSq 0 Y ω * ENNReal.ofReal (Ssum K X 1 ω) := by
  rw [ofReal_Ssum, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [(E00 K X hK hX).cnt_eq, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  by_cases h : ω ∈ (E00 K X hK hX).act i ∩ (fun ω => ((E00 K X hK hX).A i ω).2) ⁻¹' {d j}
  · rw [Set.indicator_of_mem h]
    obtain ⟨hact, hmark⟩ := h
    have hmark' : ((E00 K X hK hX).A i ω).2 = d j := hmark
    by_cases ht : ((E00 K X hK hX).A i ω).1 ∈ Set.Ioc 0 1
    · have hmem : ω ∈ (E00 K X hK hX).act i ∩
          (fun ω => (E00 K X hK hX).A i ω) ⁻¹' (Set.Ioc 0 1 ×ˢ {d j}) := ⟨hact, ht, hmark'⟩
      rw [Set.indicator_of_mem hmem, fpi, Set.indicator_of_mem
        (show (((E00 K X hK hX).A i ω).1, ω) ∈ Set.Ioc (0 : ℝ≥0) 1 ×ˢ (Set.univ : Set (Ω0 Ωp))
          from ⟨ht, trivial⟩)]
      have hqN : (E00 K X hK hX).A i ω ∈ N00 K X ω := by
        rw [(E00 K X hK hX).eq]; exact ⟨i, hact, rfl⟩
      have hb := jump_bound (μp := μp) K X x π Y ω hrep hint hqN ht.1 ht.2
      rw [hmark'] at hb
      have hdj := d_pos j
      simp only [Pi.one_apply, mul_one]
      calc ENNReal.ofReal (d j ^ 3) * ENNReal.ofReal (π ((E00 K X hK hX).A i ω).1 ω ^ 2)
          = ENNReal.ofReal ((π ((E00 K X hK hX).A i ω).1 ω * d j) ^ 2) * ENNReal.ofReal (d j) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            ring_nf
        _ ≤ 4 * (M0 μp K X).supSq 0 Y ω * ENNReal.ofReal (d j) := mul_le_mul_left hb _
    · rw [fpi, Set.indicator_of_notMem (fun h => ht h.1)]
      simp
  · rw [Set.indicator_of_notMem h]
    simp

lemma fpi_zero {x : ℝ} {π Y : ℝ≥0 → Ω0 Ωp → ℝ} (hA : (M0 μp K X).AdmA 0 x Zf π Y) :
    ∫⁻ q, fpi π q ∂(lebPos.prod (P0 μp)) = 0 := by
  obtain ⟨hπ, hW, hQ⟩ := hA
  have hQE := hQ _ _ _ _ (inMt_Ed K X hK hX hd)
  have hfp := measurable_fpi K X hK hX hd hπ
  have hf' : Measurable (fpi π) := hfp.mono (pred_le_prod _) le_rfl
  have hSj : ∀ j, Measurable (fun ω => ∑' i, ((E00 K X hK hX).act i ∩
      (fun ω => ((E00 K X hK hX).A i ω).2) ⁻¹' {d j}).indicator
      (fun ω => fpi π (((E00 K X hK hX).A i ω).1, ω)) ω) := fun j =>
    Measurable.ennreal_tsum fun i =>
      (hf'.comp (((E00 K X hK hX).measA i).fst.prodMk measurable_id)).indicator
        (((E00 K X hK hX).measAct i).inter
          (((E00 K X hK hX).measA i).snd (measurableSet_singleton _)))
  have hLHS : ∫⁻ ω, ∑' j, ENNReal.ofReal (d j ^ 3) * ∑' i, ((E00 K X hK hX).act i ∩
        (fun ω => ((E00 K X hK hX).A i ω).2) ⁻¹' {d j}).indicator
        (fun ω => fpi π (((E00 K X hK hX).A i ω).1, ω)) ω ∂(P0 μp)
      = ⊤ * ∫⁻ q, fpi π q ∂(lebPos.prod (P0 μp)) := by
    rw [lintegral_tsum fun j => ((hSj j).const_mul _).aemeasurable]
    have hj : ∀ j, ∫⁻ ω, ENNReal.ofReal (d j ^ 3) * ∑' i, ((E00 K X hK hX).act i ∩
        (fun ω => ((E00 K X hK hX).A i ω).2) ⁻¹' {d j}).indicator
        (fun ω => fpi π (((E00 K X hK hX).A i ω).1, ω)) ω ∂(P0 μp) =
        ENNReal.ofReal (d j ^ 3) * (w j * ∫⁻ q, fpi π q ∂(lebPos.prod (P0 μp))) := by
      intro j
      rw [lintegral_const_mul _ (hSj j)]
      have hcf := cf (E00 K X hK hX) (M0 μp K X).filt (P0 μp) (isFPoisson_M0 K X hK hX hd)
        (measurableSet_singleton (d j)) (fpi π) hfp
      rw [nu_singleton] at hcf
      rw [hcf]
    rw [tsum_congr hj]
    have h3 := lintegral_nu_three
    rw [lintegral_nu] at h3
    rw [← h3, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun j => ?_
    rw [abs_of_pos (d_pos j)]
    ring
  have hgood : ∀ᵐ ω ∂(P0 μp), (∀ r : ℚ, (r : ℝ).toNNReal ≤ 1 →
      Y (r : ℝ).toNNReal ω = Rep K X x π (r : ℝ).toNNReal ω) ∧
      IntegrableOn (fun u : ℝ => π u.toNNReal ω) (Set.Icc 0 1) := by
    have h1 : ∀ᵐ ω ∂(P0 μp), ∀ r : ℚ, (r : ℝ).toNNReal ≤ 1 →
        Y (r : ℝ).toNNReal ω = Rep K X x π (r : ℝ).toNNReal ω := by
      rw [ae_all_iff]
      intro r
      by_cases hr : (r : ℝ).toNNReal ≤ 1
      · filter_upwards [rep_ae K X hK hX hd hW _ hr] with ω h using fun _ => h.1
      · exact Eventually.of_forall fun ω h => absurd h hr
    filter_upwards [h1, rep_ae K X hK hX hd hW 0 zero_le] with ω h1 h2 using ⟨h1, h2.2⟩
  have hEm : Measurable (fun ω => ENNReal.ofReal (Ed K X (M0 μp K X).T ω)) :=
    ((measurable_filt_Ed K X hK hX hd 1).mono ((M0 μp K X).filt.le 1) le_rfl).ennreal_ofReal
  have hup : ∫⁻ ω, ∑' j, ENNReal.ofReal (d j ^ 3) * ∑' i, ((E00 K X hK hX).act i ∩
        (fun ω => ((E00 K X hK hX).A i ω).2) ⁻¹' {d j}).indicator
        (fun ω => fpi π (((E00 K X hK hX).A i ω).1, ω)) ω ∂(P0 μp)
      ≤ 4 * ∫⁻ ω, (M0 μp K X).supSq 0 Y ω ∂((M0 μp K X).Qm (Ed K X)) := by
    rw [Market.Qm, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hEm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← lintegral_const_mul' 4 _ (by norm_num)]
    refine lintegral_mono_ae ?_
    filter_upwards [hgood] with ω hω
    refine (bound_pw K X hK hX hd x π Y ω hω.1 hω.2).trans ?_
    have hle : ENNReal.ofReal (Ssum K X 1 ω) ≤ ENNReal.ofReal (Ed K X (M0 μp K X).T ω) := by
      refine ENNReal.ofReal_le_ofReal ?_
      show Ssum K X 1 ω ≤ Ed K X 1 ω
      have hm := m1_eq
      simp only [Ed, min_self, NNReal.coe_one, mul_one]
      linarith
    simp only [Pi.mul_apply]
    rw [mul_comm (ENNReal.ofReal (Ed K X (M0 μp K X).T ω)), ← mul_assoc]
    exact mul_le_mul' le_rfl hle
  by_contra hI
  rw [hLHS, ENNReal.top_mul hI] at hup
  exact absurd (lt_of_le_of_lt hup (ENNReal.mul_lt_top (by norm_num) hQE)) (lt_irrefl _)

end MonotoneMVJump.Compare.CE


