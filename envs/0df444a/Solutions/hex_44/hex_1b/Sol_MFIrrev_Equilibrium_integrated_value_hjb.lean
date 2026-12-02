-- Prove2me | solution 1 for MFIrrev.Equilibrium.integrated_value_hjb
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:21:00.757844+00:00
-- url     : https://prove2.me/submissions/c495cbca-ec6c-4874-bdfe-231114ff8f44

import Mathlib
import Definitions.hex_93.hex_c4.Def_MFIrrev_Equilibrium_Analytic

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrevHJB
open MFIrrev.Equilibrium

noncomputable def Wf (v : ℝ → Fin 2 → ℝ) (a k : Fin 2 → ℝ) : ℝ → Fin 2 → ℝ :=
  fun z i => k i + ∫ u in (a i)..z, v u i

lemma W_hasDerivAt (v : ℝ → Fin 2 → ℝ) (a k : Fin 2 → ℝ) (ha : ∀ j, 0 < a j)
    (hv : ∀ j, ContinuousOn (fun y => v y j) (Ioi 0)) (i : Fin 2) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun z => Wf v a k z i) (v y i) y := by
  have hsub : uIcc (a i) y ⊆ Ioi 0 := by
    intro z hz
    exact lt_of_lt_of_le (lt_inf_iff.2 ⟨ha i, hy⟩) hz.1
  have hint : IntervalIntegrable (fun z => v z i) volume (a i) y :=
    ((hv i).mono hsub).intervalIntegrable
  have hm : StronglyMeasurableAtFilter (fun z => v z i) (𝓝 y) volume :=
    (hv i).stronglyMeasurableAtFilter isOpen_Ioi y hy
  have hc : ContinuousAt (fun z => v z i) y := (hv i).continuousAt (Ioi_mem_nhds hy)
  have := (intervalIntegral.integral_hasDerivAt_right hint hm hc).const_add (k i)
  exact this

lemma W_deriv_ev (v : ℝ → Fin 2 → ℝ) (a k : Fin 2 → ℝ) (ha : ∀ j, 0 < a j)
    (hv : ∀ j, ContinuousOn (fun y => v y j) (Ioi 0)) (i : Fin 2) {y : ℝ} (hy : 0 < y) :
    deriv (fun z => Wf v a k z i) =ᶠ[𝓝 y] fun z => v z i :=
  Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz => (W_hasDerivAt v a k ha hv i hz).deriv

lemma W_deriv2 (v : ℝ → Fin 2 → ℝ) (a k : Fin 2 → ℝ) (ha : ∀ j, 0 < a j)
    (hv : ∀ j, ContinuousOn (fun y => v y j) (Ioi 0)) (i : Fin 2) {y : ℝ} (hy : 0 < y) :
    deriv (deriv fun z => Wf v a k z i) y = deriv (fun z => v z i) y :=
  (W_deriv_ev v a k ha hv i hy).deriv_eq


/-- `H_j(y)`: the left-hand side of (4.10) for `w = Wf`, written with `v` in place of `w'`. -/
noncomputable def Hf (m : Params) (Q : Fin 2 → ℝ) (v : ℝ → Fin 2 → ℝ) (a k : Fin 2 → ℝ)
    (j : Fin 2) (y : ℝ) : ℝ :=
  m.σ j ^ 2 / 2 * y ^ 2 * deriv (fun z => v z j) y - m.δ * y * v y j
    + (genMat m j 0 * Wf v a k y 0 + genMat m j 1 * Wf v a k y 1)
    - m.ρ * Wf v a k y j + eta m Q j * y - m.c * y ^ 2

lemma genL_eq (m : Params) (Q : Fin 2 → ℝ) (v : ℝ → Fin 2 → ℝ) (a k : Fin 2 → ℝ)
    (ha : ∀ j, 0 < a j) (hv : ∀ j, ContinuousOn (fun y => v y j) (Ioi 0)) (j : Fin 2)
    {y : ℝ} (hy : 0 < y) :
    genL m (Wf v a k) y j - m.ρ * Wf v a k y j + eta m Q j * y - m.c * y ^ 2
      = Hf m Q v a k j y := by
  unfold genL Hf
  rw [W_deriv2 v a k ha hv j hy, (W_hasDerivAt v a k ha hv j hy).deriv, Fin.sum_univ_two]

lemma D_zero (m : Params) (v : ℝ → Fin 2 → ℝ) (a : Fin 2 → ℝ) (j : Fin 2)
    (h417_3 : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → m.κ - v y j = 0)
    {z : ℝ} (hz0 : 0 < z) (hza : z < a j) : deriv (fun y => v y j) z = 0 := by
  have hev : (fun y => v y j) =ᶠ[𝓝 z] fun _ => m.κ :=
    Filter.eventually_of_mem (Ioo_mem_nhds hz0 hza) fun u hu => by
      have := h417_3 j u hu.1 hu.2.le
      simp only
      linarith
  rw [hev.deriv_eq, deriv_const]

lemma D_at_a (m : Params) (v : ℝ → Fin 2 → ℝ) (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j) (j : Fin 2)
    (hv1 : ∀ j, ContDiffOn ℝ 1 (fun y => v y j) (Ioi 0))
    (h417_3 : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → m.κ - v y j = 0) :
    deriv (fun y => v y j) (a j) = 0 := by
  have hcont : ContinuousOn (deriv fun y => v y j) (Ioi 0) :=
    (hv1 j).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have h1 : Tendsto (deriv fun y => v y j) (𝓝[<] (a j)) (𝓝 (deriv (fun y => v y j) (a j))) :=
    ((hcont.continuousAt (Ioi_mem_nhds (ha j))).tendsto).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (deriv fun y => v y j) (𝓝[<] (a j)) (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT (ha j))
      fun z hz => (D_zero m v a j h417_3 hz.1 hz.2).symm)
  exact tendsto_nhds_unique h1 h2


lemma H_hasDerivAt (m : Params) (Q : Fin 2 → ℝ) (v : ℝ → Fin 2 → ℝ) (a k : Fin 2 → ℝ)
    (ha : ∀ j, 0 < a j) (j : Fin 2)
    (hv1 : ∀ j, ContDiffOn ℝ 1 (fun y => v y j) (Ioi 0))
    {y : ℝ} (hy : 0 < y) (hD : DifferentiableAt ℝ (deriv fun z => v z j) y) :
    HasDerivAt (Hf m Q v a k j)
      (genLbar m v y j - (m.ρ + m.δ) * v y j + eta m Q j - 2 * m.c * y) y := by
  have hvc : ∀ j, ContinuousOn (fun y => v y j) (Ioi 0) := fun j => (hv1 j).continuousOn
  have hV : HasDerivAt (fun z => v z j) (deriv (fun z => v z j) y) y :=
    (((hv1 j).differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hy)).hasDerivAt
  have hW : ∀ i, HasDerivAt (fun z => Wf v a k z i) (v y i) y :=
    fun i => W_hasDerivAt v a k ha hvc i hy
  have h := (((((hasDerivAt_id y).pow 2).const_mul (m.σ j ^ 2 / 2)).mul hD.hasDerivAt).sub
    (((hasDerivAt_id y).const_mul m.δ).mul hV)).add
    (((hW 0).const_mul (genMat m j 0)).add ((hW 1).const_mul (genMat m j 1)))
  have h' := ((h.sub ((hW j).const_mul m.ρ)).add ((hasDerivAt_id y).const_mul (eta m Q j))).sub
    (((hasDerivAt_id y).pow 2).const_mul m.c)
  unfold genLbar
  rw [Fin.sum_univ_two]
  exact h'.congr_deriv (by simp only [id, Pi.pow_apply]; ring)

lemma H_contAt (m : Params) (Q : Fin 2 → ℝ) (v : ℝ → Fin 2 → ℝ) (a k : Fin 2 → ℝ)
    (ha : ∀ j, 0 < a j) (j : Fin 2)
    (hv1 : ∀ j, ContDiffOn ℝ 1 (fun y => v y j) (Ioi 0)) {y : ℝ} (hy : 0 < y) :
    ContinuousAt (Hf m Q v a k j) y := by
  have hvc : ∀ j, ContinuousOn (fun y => v y j) (Ioi 0) := fun j => (hv1 j).continuousOn
  have hD : ContinuousAt (deriv fun z => v z j) y :=
    ((hv1 j).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).continuousAt (Ioi_mem_nhds hy)
  have hV : ContinuousAt (fun z => v z j) y := (hvc j).continuousAt (Ioi_mem_nhds hy)
  have hW : ∀ i, ContinuousAt (fun z => Wf v a k z i) y :=
    fun i => (W_hasDerivAt v a k ha hvc i hy).continuousAt
  unfold Hf
  fun_prop


lemma H_at_a (m : Params) (Q : Fin 2 → ℝ) (v : ℝ → Fin 2 → ℝ) (a k : Fin 2 → ℝ)
    (ha : ∀ j, 0 < a j) (j : Fin 2)
    (hv1 : ∀ j, ContDiffOn ℝ 1 (fun y => v y j) (Ioi 0))
    (h417_3 : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → m.κ - v y j = 0)
    (h418_1 : -(m.ρ + m.p 0) * k 0 + m.p 0 * k 1 + (eta m Q 0 - m.δ * m.κ) * a 0 - m.c * a 0 ^ 2
      - m.p 0 * ∫ y in (a 0)..(a 1), v y 1 = 0)
    (h418_2 : m.p 1 * k 0 - (m.ρ + m.p 1) * k 1 + (eta m Q 1 - m.δ * m.κ) * a 1 - m.c * a 1 ^ 2
      + m.p 1 * ∫ y in (a 0)..(a 1), v y 0 = 0) :
    Hf m Q v a k j (a j) = 0 := by
  have hD := D_at_a m v a ha j hv1 h417_3
  have hV : v (a j) j = m.κ := by have := h417_3 j (a j) (ha j) le_rfl; linarith
  unfold Hf
  rw [hD, hV]
  fin_cases j
  · simp only [Wf, Fin.zero_eta, intervalIntegral.integral_same, add_zero, genMat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [intervalIntegral.integral_symm (a 0) (a 1)]
    linear_combination h418_1
  · simp only [Wf, Fin.mk_one, intervalIntegral.integral_same, add_zero, genMat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linear_combination h418_2

lemma H_main (m : Params) (Q : Fin 2 → ℝ) (v : ℝ → Fin 2 → ℝ) (a k : Fin 2 → ℝ)
    (ha : ∀ j, 0 < a j) (j : Fin 2)
    (hv1 : ∀ j, ContDiffOn ℝ 1 (fun y => v y j) (Ioi 0))
    (hv2 : ∀ j, ContDiffOn ℝ 2 (fun y => v y j) (Ioi (a j)))
    (h417_1 : ∀ j, ∀ y : ℝ, 0 < y → y < a j →
      genLbar m v y j - (m.ρ + m.δ) * v y j + eta m Q j - 2 * m.c * y ≥ 0)
    (h417_2 : ∀ j, ∀ y : ℝ, a j < y →
      genLbar m v y j - (m.ρ + m.δ) * v y j + eta m Q j - 2 * m.c * y = 0)
    (h417_3 : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → m.κ - v y j = 0)
    (hHa : Hf m Q v a k j (a j) = 0) :
    (∀ y, 0 < y → y < a j → Hf m Q v a k j y ≤ 0) ∧ (∀ y, a j ≤ y → Hf m Q v a k j y = 0) := by
  -- differentiability of `v'` away from the barrier
  have hDd : ∀ y, 0 < y → y ≠ a j → DifferentiableAt ℝ (deriv fun z => v z j) y := by
    intro y hy hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hev : (deriv fun z => v z j) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Ioo_mem_nhds hy h) fun u hu => D_zero m v a j h417_3 hu.1 hu.2
      exact ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev).differentiableAt
    · exact (((hv2 j).deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn
        one_ne_zero).differentiableAt (Ioi_mem_nhds h)
  have hHd : ∀ y, 0 < y → y ≠ a j → HasDerivAt (Hf m Q v a k j)
      (genLbar m v y j - (m.ρ + m.δ) * v y j + eta m Q j - 2 * m.c * y) y :=
    fun y hy hne => H_hasDerivAt m Q v a k ha j hv1 hy (hDd y hy hne)
  have hHc : ∀ y, 0 < y → ContinuousAt (Hf m Q v a k j) y :=
    fun y hy => H_contAt m Q v a k ha j hv1 hy
  constructor
  · intro y hy hya
    have hmono : MonotoneOn (Hf m Q v a k j) (Icc y (a j)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun z hz => (hHc z (lt_of_lt_of_le hy hz.1)).continuousWithinAt
      · rw [interior_Icc]
        exact fun z hz => (hHd z (hy.trans hz.1) hz.2.ne).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro z hz
        rw [(hHd z (hy.trans hz.1) hz.2.ne).deriv]
        exact h417_1 j z (hy.trans hz.1) hz.2
    have := hmono ⟨le_rfl, hya.le⟩ ⟨hya.le, le_rfl⟩ hya.le
    linarith
  · intro y hy
    have hD : ∀ z ∈ interior (Ici (a j)), HasDerivAt (Hf m Q v a k j) 0 z := by
      rw [interior_Ici]
      intro z hz
      have := hHd z ((ha j).trans hz) (ne_of_gt hz)
      rwa [h417_2 j z hz] at this
    have hc : ContinuousOn (Hf m Q v a k j) (Ici (a j)) :=
      fun z hz => (hHc z (lt_of_lt_of_le (ha j) hz)).continuousWithinAt
    have hmono : MonotoneOn (Hf m Q v a k j) (Ici (a j)) :=
      monotoneOn_of_deriv_nonneg (convex_Ici _) hc
        (fun z hz => (hD z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => by rw [(hD z hz).deriv])
    have hanti : AntitoneOn (Hf m Q v a k j) (Ici (a j)) :=
      antitoneOn_of_deriv_nonpos (convex_Ici _) hc
        (fun z hz => (hD z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => by rw [(hD z hz).deriv])
    have h1 := hmono (show a j ∈ Ici (a j) from mem_Ici.2 le_rfl) hy hy
    have h2 := hanti (show a j ∈ Ici (a j) from mem_Ici.2 le_rfl) hy hy
    linarith


lemma W_affine (m : Params) (v : ℝ → Fin 2 → ℝ) (a k : Fin 2 → ℝ) (j : Fin 2)
    (h417_3 : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → m.κ - v y j = 0)
    {y : ℝ} (hy : 0 ≤ y) (hya : y ≤ a j) : Wf v a k y j = k j + (y - a j) * m.κ := by
  unfold Wf
  have : ∫ u in (a j)..y, v u j = ∫ u in (a j)..y, m.κ := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_ge hya] at hx
    have := h417_3 j x (lt_of_le_of_lt hy hx.1) hx.2
    linarith
  rw [this, intervalIntegral.integral_const, smul_eq_mul]

lemma W_smooth (m : Params) (v : ℝ → Fin 2 → ℝ) (a k : Fin 2 → ℝ) (ha : ∀ j, 0 < a j)
    (j : Fin 2) (hv1 : ∀ j, ContDiffOn ℝ 1 (fun y => v y j) (Ioi 0))
    (h417_3 : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → m.κ - v y j = 0) :
    ContDiffOn ℝ 2 (fun y => Wf v a k y j) (Ici 0) := by
  have hvc : ∀ j, ContinuousOn (fun y => v y j) (Ioi 0) := fun j => (hv1 j).continuousOn
  have hopen : ContDiffOn ℝ 2 (fun y => Wf v a k y j) (Ioi 0) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun y hy => (W_hasDerivAt v a k ha hvc j hy).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (hv1 j).congr fun y hy => (W_hasDerivAt v a k ha hvc j hy).deriv
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  rcases (mem_Ici.1 hx).lt_or_eq with hx0 | hx0
  · exact ⟨Ioi 0, isOpen_Ioi, hx0, hopen.mono inter_subset_right⟩
  · refine ⟨Iio (a j), isOpen_Iio, hx0 ▸ ha j, ?_⟩
    have hc : ContDiff ℝ 2 (fun y : ℝ => k j + (y - a j) * m.κ) := by fun_prop
    exact hc.contDiffOn.congr fun y hy => W_affine m v a k j h417_3 hy.1 hy.2.le


lemma W_growth (v : ℝ → Fin 2 → ℝ) (a k : Fin 2 → ℝ) (ha : ∀ j, 0 < a j)
    (hgrowth : ∃ C : ℝ, ∀ j, ∀ y : ℝ, 0 < y → |v y j| ≤ C * (1 + y)) :
    ∃ K : ℝ, 0 < K ∧ ∀ j, ∀ y : ℝ, 0 ≤ y → |Wf v a k y j| ≤ K * (1 + |y| ^ 2) := by
  obtain ⟨C, hC⟩ := hgrowth
  set A := a 0 + a 1 with hA
  have hA0 : 0 ≤ A := by have := ha 0; have := ha 1; linarith
  have haA : ∀ j, a j ≤ A := by
    intro j; fin_cases j
    · show a 0 ≤ A; have := ha 1; linarith
    · show a 1 ≤ A; have := ha 0; linarith
  refine ⟨|k 0| + |k 1| + 2 * |C| * (1 + A) ^ 2 + 1, by positivity, ?_⟩
  intro j y hy
  have hint : ‖∫ u in (a j)..y, v u j‖ ≤ |C| * (1 + A + y) * |y - a j| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt (le_inf (ha j).le hy) hx.1
    have hxA : x ≤ A + y := le_trans hx.2 (sup_le (by linarith [haA j]) (by linarith))
    rw [Real.norm_eq_abs]
    calc |v x j| ≤ C * (1 + x) := hC j x hx0
      _ ≤ |C| * (1 + x) := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
      _ ≤ |C| * (1 + A + y) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
  rw [Real.norm_eq_abs] at hint
  have hya : |y - a j| ≤ 1 + A + y := by
    rw [abs_le]; constructor <;> linarith [haA j, ha j]
  have hkj : |k j| ≤ |k 0| + |k 1| := by
    fin_cases j
    · show |k 0| ≤ _; linarith [abs_nonneg (k 1)]
    · show |k 1| ≤ _; linarith [abs_nonneg (k 0)]
  have hsq : (1 + A + y) ^ 2 ≤ 2 * (1 + A) ^ 2 * (1 + y ^ 2) := by
    have h1A : 1 ≤ (1 + A) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (1 + A - y), mul_nonneg (sq_nonneg y) (sub_nonneg.2 h1A)]
  have hCabs := abs_nonneg C
  have h1 : |C| * (1 + A + y) * |y - a j| ≤ |C| * (1 + A + y) ^ 2 := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hya (by positivity)
  rw [sq_abs]
  calc |Wf v a k y j| ≤ |k j| + |∫ u in (a j)..y, v u j| := abs_add_le _ _
    _ ≤ (|k 0| + |k 1|) * (1 + y ^ 2) + 2 * |C| * (1 + A) ^ 2 * (1 + y ^ 2) := by
        have : |k j| ≤ (|k 0| + |k 1|) * (1 + y ^ 2) := by
          nlinarith [sq_nonneg y, abs_nonneg (k 0), abs_nonneg (k 1)]
        nlinarith [mul_le_mul_of_nonneg_left hsq hCabs]
    _ ≤ _ := by nlinarith [sq_nonneg y]

theorem main (m : Params) (Q : Fin 2 → ℝ) (v : ℝ → Fin 2 → ℝ)
    (a k : Fin 2 → ℝ) (ha : ∀ j, 0 < a j)
    (hv1 : ∀ j, ContDiffOn ℝ 1 (fun y => v y j) (Ioi 0))
    (hv2 : ∀ j, ContDiffOn ℝ 2 (fun y => v y j) (Ioi (a j)))
    (h417_1 : ∀ j, ∀ y : ℝ, 0 < y → y < a j →
      genLbar m v y j - (m.ρ + m.δ) * v y j + eta m Q j - 2 * m.c * y ≥ 0)
    (h417_2 : ∀ j, ∀ y : ℝ, a j < y →
      genLbar m v y j - (m.ρ + m.δ) * v y j + eta m Q j - 2 * m.c * y = 0)
    (h417_3 : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → m.κ - v y j = 0)
    (hreg : ∀ j, ∀ y : ℝ, 0 < y → (v y j < m.κ ↔ a j < y))
    (hgrowth : ∃ C : ℝ, ∀ j, ∀ y : ℝ, 0 < y → |v y j| ≤ C * (1 + y))
    (h418_1 : -(m.ρ + m.p 0) * k 0 + m.p 0 * k 1 + (eta m Q 0 - m.δ * m.κ) * a 0 - m.c * a 0 ^ 2
      - m.p 0 * ∫ y in (a 0)..(a 1), v y 1 = 0)
    (h418_2 : m.p 1 * k 0 - (m.ρ + m.p 1) * k 1 + (eta m Q 1 - m.δ * m.κ) * a 1 - m.c * a 1 ^ 2
      + m.p 1 * ∫ y in (a 0)..(a 1), v y 0 = 0) :
    (∀ j, ContDiffOn ℝ 2 (fun y => Wf v a k y j) (Ici 0)) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ j, ∀ y : ℝ, 0 ≤ y → |Wf v a k y j| ≤ K * (1 + |y| ^ 2)) ∧
    (∀ j, ∀ y : ℝ, 0 < y → (deriv (fun z => Wf v a k z j) y < m.κ ↔ a j < y)) ∧
    (∀ j, ∀ y : ℝ, 0 < y → y < a j →
      genL m (Wf v a k) y j - m.ρ * Wf v a k y j + eta m Q j * y - m.c * y ^ 2 ≤ 0) ∧
    (∀ j, ∀ y : ℝ, 0 < y → a j ≤ y →
      genL m (Wf v a k) y j - m.ρ * Wf v a k y j + eta m Q j * y - m.c * y ^ 2 = 0) ∧
    (∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → deriv (fun z => Wf v a k z j) y - m.κ = 0) ∧
    (∀ j, ∀ y : ℝ, 0 < y → a j < y → deriv (fun z => Wf v a k z j) y - m.κ < 0) := by
  have hvc : ∀ j, ContinuousOn (fun y => v y j) (Ioi 0) := fun j => (hv1 j).continuousOn
  have hd : ∀ j y, 0 < y → deriv (fun z => Wf v a k z j) y = v y j :=
    fun j y hy => (W_hasDerivAt v a k ha hvc j hy).deriv
  have hH := fun j => H_main m Q v a k ha j hv1 hv2 h417_1 h417_2 h417_3
    (H_at_a m Q v a k ha j hv1 h417_3 h418_1 h418_2)
  refine ⟨fun j => W_smooth m v a k ha j hv1 h417_3, W_growth v a k ha hgrowth, ?_, ?_, ?_, ?_, ?_⟩
  · intro j y hy; rw [hd j y hy]; exact hreg j y hy
  · intro j y hy hya
    rw [genL_eq m Q v a k ha hvc j hy]; exact (hH j).1 y hy hya
  · intro j y hy hya
    rw [genL_eq m Q v a k ha hvc j hy]; exact (hH j).2 y hya
  · intro j y hy hya; rw [hd j y hy]; linarith [h417_3 j y hy hya]
  · intro j y hy hya; rw [hd j y hy]; linarith [(hreg j y hy).2 hya]

end MFIrrevHJB

open MeasureTheory ProbabilityTheory Filter Set MFIrrev.Equilibrium in
theorem solution (m : Params) (Q : Fin 2 → ℝ) (v : ℝ → Fin 2 → ℝ)
    (a k : Fin 2 → ℝ) (ha : ∀ j, 0 < a j)
    (hv1 : ∀ j, ContDiffOn ℝ 1 (fun y => v y j) (Ioi 0))
    (hv2 : ∀ j, ContDiffOn ℝ 2 (fun y => v y j) (Ioi (a j)))
    (h417_1 : ∀ j, ∀ y : ℝ, 0 < y → y < a j →
      genLbar m v y j - (m.ρ + m.δ) * v y j + eta m Q j - 2 * m.c * y ≥ 0)
    (h417_2 : ∀ j, ∀ y : ℝ, a j < y →
      genLbar m v y j - (m.ρ + m.δ) * v y j + eta m Q j - 2 * m.c * y = 0)
    (h417_3 : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → m.κ - v y j = 0)
    (hreg : ∀ j, ∀ y : ℝ, 0 < y → (v y j < m.κ ↔ a j < y))
    (hgrowth : ∃ C : ℝ, ∀ j, ∀ y : ℝ, 0 < y → |v y j| ≤ C * (1 + y))
    (h418_1 : -(m.ρ + m.p 0) * k 0 + m.p 0 * k 1 + (eta m Q 0 - m.δ * m.κ) * a 0 - m.c * a 0 ^ 2
      - m.p 0 * ∫ y in (a 0)..(a 1), v y 1 = 0)
    (h418_2 : m.p 1 * k 0 - (m.ρ + m.p 1) * k 1 + (eta m Q 1 - m.δ * m.κ) * a 1 - m.c * a 1 ^ 2
      + m.p 1 * ∫ y in (a 0)..(a 1), v y 0 = 0) :
    (∀ j, ContDiffOn ℝ 2 (fun y => k j + ∫ z in (a j)..y, v z j) (Ici 0)) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ j, ∀ y : ℝ, 0 ≤ y →
      |k j + ∫ z in (a j)..y, v z j| ≤ K * (1 + |y| ^ 2)) ∧
    (∀ j, ∀ y : ℝ, 0 < y →
      (deriv (fun z => k j + ∫ u in (a j)..z, v u j) y < m.κ ↔ a j < y)) ∧
    (∀ j, ∀ y : ℝ, 0 < y → y < a j →
      genL m (fun z i => k i + ∫ u in (a i)..z, v u i) y j
        - m.ρ * (k j + ∫ u in (a j)..y, v u j) + eta m Q j * y - m.c * y ^ 2 ≤ 0) ∧
    (∀ j, ∀ y : ℝ, 0 < y → a j ≤ y →
      genL m (fun z i => k i + ∫ u in (a i)..z, v u i) y j
        - m.ρ * (k j + ∫ u in (a j)..y, v u j) + eta m Q j * y - m.c * y ^ 2 = 0) ∧
    (∀ j, ∀ y : ℝ, 0 < y → y ≤ a j →
      deriv (fun z => k j + ∫ u in (a j)..z, v u j) y - m.κ = 0) ∧
    (∀ j, ∀ y : ℝ, 0 < y → a j < y →
      deriv (fun z => k j + ∫ u in (a j)..z, v u j) y - m.κ < 0) :=
  MFIrrevHJB.main m Q v a k ha hv1 hv2 h417_1 h417_2 h417_3 hreg hgrowth h418_1 h418_2
