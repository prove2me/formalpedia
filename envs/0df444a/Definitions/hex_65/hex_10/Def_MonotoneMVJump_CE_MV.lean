-- Prove2me | Definitions.hex_65.hex_10.Def_MonotoneMVJump_CE_MV
-- name    : MonotoneMVJump_CE_MV
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T04:56:55.386491+00:00
-- url     : https://prove2.me/theorems/651046d7-f431-5d1d-b046-ecbfa3f7e51a
-- title:
--   The MV value strictly exceeds the initial wealth
-- statement:
--   In the counterexample market, the constant strategy $\pi\equiv c$ with $c=-1/(\theta V+1)$, $V=\operatorname{Var}(S_1)$, is MV-admissible (predictable, its wealth solves the wealth equation, $E\sup_{s\le1}|X_s|^2<\infty$) and its MV utility is $x-c-\tfrac\theta2c^2V>x$. Hence
--   $$x<\sup_{\pi\in\mathcal B}\;U_\theta(X^\pi_T).$$
--
--   **Formalization Note** This file is one module of a machine-checked counterexample to Theorem 9 of the source paper; the modules are chained by imports and the final module `Def_MonotoneMVJump_CE_Final` proves `MonotoneMVJump.Compare.CE.theorem_9_false`.
-- source:
--   Counterexample to Theorem 9 (p. 28) of Li, Liang, Pang, *Comparison Between Mean-Variance and Monotone Mean-Variance Preferences Under Jump Diffusion and Stochastic Factor Model*, https://arxiv.org/abs/2211.14473v2 (Definition 2 p. 7, Definition 3 p. 19, Assumption 1 p. 27, Theorem 9 p. 28)

import Mathlib
import Definitions.hex_a3.hex_d3.Def_MonotoneMVJump_CE_Mom
import Definitions.hex_a5.hex_2e.Def_MonotoneMVJump_CE_Cadlag

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare.CE

open JacodTodorov10.LLN

variable {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} [IsProbabilityMeasure μp]
  (K : ℕ → Ωp → ℕ) (X : ℕ → ℕ → Ωp → ℝ≥0 × ℝ)

omit [MeasurableSpace Ωp] in
lemma Fs00_zero (ω : Ω0 Ωp) : Fs (N00 K X) (hfin00 K X) ω 0 = ∅ := by
  ext q
  simp only [mem_Fs, Finset.notMem_empty, iff_false, not_and]
  intro _ h1 h2
  exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)

omit [MeasurableSpace Ωp] in
lemma Ssum_min (s : ℝ≥0) (ω : Ω0 Ωp) :
    Ssum K X (min s 1) ω = ∑ q ∈ Fs (N00 K X) (hfin00 K X) ω 1, if q.1 ≤ s then |q.2| else 0 := by
  rw [Ssum, ← Finset.sum_filter]
  congr 1
  ext q
  simp only [Finset.mem_filter, mem_Fs, le_min_iff]
  tauto

omit [MeasurableSpace Ωp] in
lemma Ssum_min_le (s : ℝ≥0) (ω : Ω0 Ωp) : Ssum K X (min s 1) ω ≤ Ssum K X 1 ω := by
  rw [Ssum_min, Ssum]
  refine Finset.sum_le_sum fun q _ => ?_
  split_ifs
  · exact le_rfl
  · exact abs_nonneg _

omit [MeasurableSpace Ωp] in
lemma isCadlag_Ssum_min (ω : Ω0 Ωp) :
    KurtzProtter91.Integrals.IsCadlag fun s => Ssum K X (min s 1) ω := by
  simp_rw [Ssum_min]
  exact isCadlag_finset_sum _ _ fun q _ => isCadlag_step q.1 |q.2|

/-- the MV wealth of the constant strategy `c` -/
noncomputable def Xmv (x c : ℝ) (s : ℝ≥0) (ω : Ω0 Ωp) : ℝ :=
  x - c * (1 + m1) * ((min s 1 : ℝ≥0) : ℝ) + c * Ssum K X (min s 1) ω

variable (hK : ∀ k, Measurable (K k)) (hX : ∀ k n, Measurable (X k n))
  (hd : IsPoissonPointFamily K X mI μp)
include hK hX hd

lemma isWealth_Xmv (x c : ℝ) :
    (M0 μp K X).IsWealth 0 x Zf (fun _ _ => c) (Xmv K X x c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    have h1 : Measurable[(M0 μp K X).filt s] (Ssum K X (min s 1)) :=
      (measurable_filt_Ssum K X hK hX hd (min s 1)).mono
        ((M0 μp K X).filt.mono (min_le_left s 1)) le_rfl
    exact (measurable_const.add (h1.const_mul c)).stronglyMeasurable
  · refine Eventually.of_forall fun ω => ?_
    unfold Xmv
    refine IsCadlag.add' (IsCadlag.add' (isCadlag_const' x) ?_) ?_
    · exact isCadlag_of_continuous' (by fun_prop)
    · exact IsCadlag.mul' (isCadlag_const' c) (isCadlag_Ssum_min K X ω)
  · refine ⟨fun _ _ => 0, fun _ _ => 0, ?_, ?_, ?_⟩
    · have : (fun u ω => if (0 : ℝ≥0) < u then
          (fun (_ : ℝ≥0) (_ : Ω0 Ωp) => c) u ω * (M0 μp K X).σ (Zf u ω) else 0)
          = fun (_ : ℝ≥0) (_ : Ω0 Ωp) => (0 : ℝ) := by
        funext u ω; simp [M0, mkt]
      rw [this]; exact isItoIntegral_zero
    · have : (fun u (ω : Ω0 Ωp) => if (0 : ℝ≥0) < u then
          (fun (_ : ℝ≥0) (_ : Ω0 Ωp) => (0 : ℝ)) u ω else 0)
          = fun (_ : ℝ≥0) (_ : Ω0 Ωp) => (0 : ℝ) := by
        funext u ω; simp
      rw [this]; exact isItoIntegral_zero
    · intro s _ hs1
      refine Eventually.of_forall fun ω => ⟨?_, ?_, ?_, ?_⟩
      · exact (hfin00 K X ω (M0 μp K X).T).subset fun q hq => ⟨hq.1, hq.2.2⟩
      · show IntegrableOn (fun _ : ℝ => c * ((0 : ℝ) - 1)) _ _
        exact integrableOn_const (by simp) (by simp)
      · show Integrable (fun q : ℝ × ℝ => c * |q.2|) _
        exact (integrable_abs.const_mul c).comp_snd _
      · have hH : (fun (ω' : Ω0 Ωp) (u : ℝ≥0) (p : ℝ) => if (0 : ℝ≥0) < u then
            (fun (_ : ℝ≥0) (_ : Ω0 Ωp) => c) u ω' * (M0 μp K X).γ (Zf u ω') p else 0)
            = fun ω' u p => if (0 : ℝ≥0) < u then (fun (_ : ℝ≥0) (_ : Ω0 Ωp) => c) u ω' * |p|
              else 0 := rfl
        have hs : min s 1 = s := min_eq_left hs1
        have e1 : (M0 μp K X).ν = nu := rfl
        have e2 : (M0 μp K X).N = N00 K X := rfl
        rw [hH, e1, e2, compSum_eval (N00 K X) (hfin00 K X), compSum_eval (N00 K X) (hfin00 K X),
          Fs00_zero]
        simp only [Xmv, hs, Finset.sum_empty, NNReal.coe_zero, intervalIntegral.integral_same,
          mul_zero, sub_zero, intervalIntegral.integral_const, smul_eq_mul, sub_self, add_zero]
        rw [← Finset.mul_sum]
        simp only [M0, mkt]
        unfold Ssum
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring


lemma integrable_Ssum (s : ℝ≥0) : Integrable (Ssum K X s) (P0 μp) := by
  have h := integrable_toReal_of_lintegral_ne_top
    ((measurable_Ssum K X hK hX hd s).ennreal_ofReal.aemeasurable)
    (by rw [lintegral_ofReal_Ssum K X hK hX hd]; exact ENNReal.ofReal_ne_top)
  refine h.congr (Eventually.of_forall fun ω => ?_)
  simp [ENNReal.toReal_ofReal (Ssum_nonneg K X s ω)]

lemma lintegral_supSq_Xmv_lt_top (x c : ℝ) :
    ∫⁻ ω, (M0 μp K X).supSq 0 (Xmv K X x c) ω ∂(M0 μp K X).P < ⊤ := by
  set A : ℝ := |x| + |c| * (1 + m1) with hA
  have hA0 : 0 ≤ A := by have := m1_nonneg; positivity
  have hbound : ∀ ω, (M0 μp K X).supSq 0 (Xmv K X x c) ω ≤
      ENNReal.ofReal (2 * A ^ 2) + ENNReal.ofReal (2 * c ^ 2) *
        ENNReal.ofReal (Ssum K X 1 ω) ^ 2 := by
    intro ω
    refine iSup₂_le fun s _ => ?_
    have hS0 := Ssum_nonneg K X (min s 1) ω
    have hS1 := Ssum_min_le K X s ω
    have hmin : ((min s 1 : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast min_le_right s 1
    have hmin0 : (0 : ℝ) ≤ ((min s 1 : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    have habs : |Xmv K X x c s ω| ≤ A + |c| * Ssum K X 1 ω := by
      unfold Xmv
      calc |x - c * (1 + m1) * ((min s 1 : ℝ≥0) : ℝ) + c * Ssum K X (min s 1) ω|
          ≤ |x| + |c * (1 + m1) * ((min s 1 : ℝ≥0) : ℝ)| + |c * Ssum K X (min s 1) ω| :=
            (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
        _ ≤ |x| + |c| * (1 + m1) + |c| * Ssum K X 1 ω := by
            have hm := m1_nonneg
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 + m1),
              abs_of_nonneg hmin0, abs_of_nonneg hS0]
            have e1 : |c| * (1 + m1) * ((min s 1 : ℝ≥0) : ℝ) ≤ |c| * (1 + m1) :=
              mul_le_of_le_one_right (by positivity) hmin
            have e2 : |c| * Ssum K X (min s 1) ω ≤ |c| * Ssum K X 1 ω :=
              mul_le_mul_of_nonneg_left hS1 (abs_nonneg c)
            linarith
        _ = A + |c| * Ssum K X 1 ω := by rw [hA]
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      ← ENNReal.ofReal_pow (Ssum_nonneg K X 1 ω), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by have := Ssum_nonneg K X 1 ω; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : |Xmv K X x c s ω| ^ 2 ≤ (A + |c| * Ssum K X 1 ω) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    have h2 : (A + |c| * Ssum K X 1 ω) ^ 2 ≤ 2 * A ^ 2 + 2 * c ^ 2 * Ssum K X 1 ω ^ 2 := by
      nlinarith [sq_nonneg (A - |c| * Ssum K X 1 ω), sq_abs c]
    linarith
  calc ∫⁻ ω, (M0 μp K X).supSq 0 (Xmv K X x c) ω ∂(M0 μp K X).P
      ≤ ∫⁻ ω, ENNReal.ofReal (2 * A ^ 2) + ENNReal.ofReal (2 * c ^ 2) *
          ENNReal.ofReal (Ssum K X 1 ω) ^ 2 ∂(P0 μp) := lintegral_mono hbound
    _ = ENNReal.ofReal (2 * A ^ 2) + ENNReal.ofReal (2 * c ^ 2) *
          ∫⁻ ω, ENNReal.ofReal (Ssum K X 1 ω) ^ 2 ∂(P0 μp) := by
        rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _
          ((measurable_Ssum K X hK hX hd 1).ennreal_ofReal.pow_const 2)]
        simp
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top
        ENNReal.ofReal_lt_top (lintegral_Ssum_sq_lt_top K X hK hX hd 1)⟩

lemma admB_Xmv (x c : ℝ) :
    (M0 μp K X).AdmB 0 x Zf (fun _ _ => c) (Xmv K X x c) :=
  ⟨stronglyMeasurable_const, isWealth_Xmv K X hK hX hd x c,
    lintegral_supSq_Xmv_lt_top K X hK hX hd x c⟩

lemma mvU_Xmv (θ x c : ℝ) :
    (M0 μp K X).mvU θ (Xmv K X x c (M0 μp K X).T) =
      x - c - θ / 2 * (c ^ 2 * variance (Ssum K X 1) (P0 μp)) := by
  have hT : (M0 μp K X).T = 1 := rfl
  have hX1 : Xmv K X x c (M0 μp K X).T = fun ω => (x - c * (1 + m1)) + c * Ssum K X 1 ω := by
    funext ω; rw [hT]; simp [Xmv]
  unfold Market.mvU
  rw [hX1]
  have hmeas := (measurable_Ssum K X hK hX hd 1).aestronglyMeasurable (μ := P0 μp)
  show ∫ ω, (x - c * (1 + m1) + c * Ssum K X 1 ω) ∂(P0 μp) - θ / 2 *
    variance (fun ω => x - c * (1 + m1) + c * Ssum K X 1 ω) (P0 μp) = _
  rw [variance_const_add (hmeas.const_mul c), variance_const_mul]
  rw [integral_add (integrable_const _) ((integrable_Ssum K X hK hX hd 1).const_mul c),
    integral_const, integral_const_mul, integral_Ssum K X hK hX hd]
  simp
  ring

/-- the MV value strictly exceeds the initial wealth -/
lemma lt_mvValue (θ : ℝ) (hθ : 0 < θ) (x : ℝ) :
    ((x : ℝ) : EReal) < (M0 μp K X).mvValue 0 θ x Zf := by
  set V := variance (Ssum K X 1) (P0 μp) with hV
  have hV0 : 0 ≤ V := variance_nonneg _ _
  set c : ℝ := -1 / (θ * V + 1) with hc
  have hpos : 0 < θ * V + 1 := by positivity
  have hU : x < (M0 μp K X).mvU θ (Xmv K X x c (M0 μp K X).T) := by
    rw [mvU_Xmv K X hK hX hd]
    have : 0 < -c - θ / 2 * (c ^ 2 * V) := by
      rw [hc]
      field_simp
      nlinarith [mul_nonneg hθ.le hV0]
    linarith
  calc ((x : ℝ) : EReal) < (((M0 μp K X).mvU θ (Xmv K X x c (M0 μp K X).T) : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.mpr hU
    _ ≤ (M0 μp K X).mvValue 0 θ x Zf :=
        le_iSup_of_le (fun _ _ => c) (le_iSup_of_le (Xmv K X x c)
          (le_iSup_of_le (admB_Xmv K X hK hX hd x c) le_rfl))

end MonotoneMVJump.Compare.CE


