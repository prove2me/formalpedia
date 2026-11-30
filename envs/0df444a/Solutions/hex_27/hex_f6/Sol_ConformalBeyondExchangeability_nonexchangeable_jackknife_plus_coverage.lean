-- Prove2me | solution 1 for ConformalBeyondExchangeability.nonexchangeable_jackknife_plus_coverage
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:15:31.721563+00:00
-- url     : https://prove2.me/submissions/6fb4770d-b362-4f74-a6c1-744b295b4bdb

import Mathlib
import Definitions.hex_7e.hex_3e.Def_ConformalBeyondExchangeability_Basic

open MeasureTheory

namespace ConformalBeyondExchangeability

theorem _root_.solution {X T : Type*} [MeasurableSpace X] {n : ℕ}
    (P : Measure (Fin (n + 1) → X × ℝ)) [IsProbabilityMeasure P]
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (alg : TaggedAlg X T) (t : Fin (n + 1) → T) (hR : Measurable (jackResiduals alg t)) :
    1 - 2 * α - swapGap P w (jackResiduals alg t) ≤ jackCoverage P alg t w α := by
  classical
  have endpoints {m : ℕ} (p : Fin m → ℝ) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1)
      (l u : Fin m → EReal) (y : EReal)
      (h : ¬ (wQuantileUpper p l α ≤ y ∧ y ≤ wQuantile p u (1-α))) :
      1-α ≤ ∑ j, if y < l j ∨ u j < y then p j else 0 := by
    by_cases hl : wQuantileUpper p l α ≤ y
    · have hu : wQuantile p u (1-α) < y := lt_of_not_ge (fun hy => h ⟨hl, hy⟩)
      obtain ⟨q, hq, hqy⟩ := sInf_lt_iff.mp hu
      exact hq.trans (Finset.sum_le_sum fun j _ => by
        by_cases hj : u j ≤ q
        · simp [hj, hj.trans_lt hqy]
        · simp [hj]; split <;> simp [hp])
    · obtain ⟨q, hq, hyq⟩ := lt_sSup_iff.mp (lt_of_not_ge hl)
      change (∑ j, if l j < q then p j else 0) ≤ α at hq
      have hsplit : ∑ j, p j ≤ (∑ j, if l j < q then p j else 0) +
          ∑ j, if y < l j ∨ u j < y then p j else 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : l j < q
        · simp [hj]; split <;> simp [hp]
        · simp [hj, hyq.trans_le (le_of_not_gt hj)]
      linarith
  have models (z : Fin (n+1) → X × ℝ) (k j : Fin (n+1)) :
      looSwapModel alg t z k j = ltoModel alg t (swapData k z) (swapIdx k j) k := by
    unfold looSwapModel ltoModel swapData
    congr 2
    congr 1
    funext x
    by_cases hx : x = Equiv.swap k (Fin.last n) j <;> by_cases hk : x = k <;> simp [swapIdx, Equiv.swap_apply_eq_iff, hx, hk]
  have beats (y c r : ℝ) (hr : 0 ≤ r) (h : y < c-r ∨ c+r < y) : r < |y-c| := by
    rcases h with h | h
    · rw [abs_of_nonpos (by linarith : y-c ≤ 0)]
      linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ y-c)]
      linarith
  have tournament {n : ℕ} (p : Fin (n + 1) → ℝ) (hp : ∀ i, 0 ≤ p i)
      (hp1 : ∑ i, p i = 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r : Fin (n + 1) → Fin (n + 1) → ℝ) :
      ∑ i ∈ tournamentStrangeSet p α r, p i ≤ 2 * α := by
    classical
    set S := tournamentStrangeSet p α r with hS
    set P := ∑ i ∈ S, p i with hP
    have hP0 : 0 ≤ P := Finset.sum_nonneg (fun i _ => hp i)
    have hPc : ∑ i ∈ Sᶜ, p i = 1 - P := by
      rw [← hp1, ← Finset.sum_add_sum_compl S p]; ring
    set f : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j => p i * (if r j i < r i j then p j else 0) with hf
    have hmem : ∀ i ∈ S, 1 - α ≤ ∑ j, (if r j i < r i j then p j else 0) := by
      intro i hi
      simp only [hS, tournamentStrangeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
    have h1 : (1 - α) * P ≤ ∑ i ∈ S, ∑ j, f i j := by
      rw [hP, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [hf, ← Finset.mul_sum]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hmem i hi) (hp i)
    have hsplit : ∑ i ∈ S, ∑ j, f i j = ∑ i ∈ S, ∑ j ∈ S, f i j + ∑ i ∈ S, ∑ j ∈ Sᶜ, f i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_add_sum_compl]
    have hfle : ∀ i j, f i j ≤ p i * p j := by
      intro i j
      simp only [hf]
      split_ifs
      · exact le_refl _
      · rw [mul_zero]; exact mul_nonneg (hp i) (hp j)
    have h2 : ∑ i ∈ S, ∑ j ∈ Sᶜ, f i j ≤ P * (1 - P) := by
      calc _ ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, p i * p j :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hfle i j
        _ = P * (1 - P) := by rw [← hPc, hP, Finset.sum_mul_sum]
    have h3 : 2 * ∑ i ∈ S, ∑ j ∈ S, f i j ≤ P * P := by
      have hsw : ∑ i ∈ S, ∑ j ∈ S, f i j = ∑ i ∈ S, ∑ j ∈ S, f j i := Finset.sum_comm
      have hpair : ∀ i j, f i j + f j i ≤ p i * p j := by
        intro i j
        simp only [hf]
        by_cases h : r j i < r i j
        · have h' : ¬ r i j < r j i := lt_asymm h
          rw [if_pos h, if_neg h']; simp
        · rw [if_neg h]
          split_ifs
          · linarith [mul_comm (p i) (p j)]
          · simp; exact mul_nonneg (hp i) (hp j)
      calc 2 * ∑ i ∈ S, ∑ j ∈ S, f i j
          = ∑ i ∈ S, ∑ j ∈ S, (f i j + f j i) := by
            rw [two_mul]; nth_rewrite 2 [hsw]
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
        _ ≤ ∑ i ∈ S, ∑ j ∈ S, p i * p j :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
        _ = P * P := by rw [hP, Finset.sum_mul_sum]
    nlinarith

  have weights {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
      (∀ i, 0 ≤ normWeights w i) ∧ (∑ i, normWeights w i = 1) ∧
        (∀ i, normWeights w i ≤ normWeights w (Fin.last n)) := by
    have hD : 0 < ∑ j, w j + 1 := by
      have : 0 ≤ ∑ j, w j := Finset.sum_nonneg fun j _ => (hw j).1
      linarith
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · simp only [normWeights]
      apply div_nonneg _ hD.le
      split_ifs
      · exact (hw _).1
      · exact zero_le_one
    · rw [Fin.sum_univ_castSucc]
      simp only [normWeights, Fin.val_castSucc, Fin.is_lt, dif_pos, Fin.val_last, lt_irrefl,
        dif_neg, not_false_eq_true]
      rw [← Finset.sum_div, ← add_div, div_self hD.ne']
    · simp only [normWeights, Fin.val_last, lt_irrefl, dif_neg, not_false_eq_true]
      apply div_le_div_of_nonneg_right _ hD.le
      split_ifs
      · exact (hw _).2
      · exact le_rfl

  have tv {E : Type _} [MeasurableSpace E] {n : ℕ} (P : Measure (Fin (n + 1) → E))
      [IsProbabilityMeasure P] (R : (Fin (n + 1) → E) → Fin (n + 1) → Fin (n + 1) → ℝ) (hR : Measurable R)
      (k : Fin (n + 1)) (B : Set (Fin (n + 1) → Fin (n + 1) → ℝ)) (hB : MeasurableSet B) :
      P.real (R ⁻¹' B) ≤ P.real ((fun z => R (swapData k z)) ⁻¹' B) +
        tvDist (P.map R) (P.map fun z => R (swapData k z)) := by
    have hs : Measurable fun z : Fin (n + 1) → E => swapData k z :=
      measurable_pi_lambda _ fun i => measurable_pi_apply _
    have hRk : Measurable fun z => R (swapData k z) := hR.comp hs
    haveI : IsProbabilityMeasure (P.map R) := Measure.isProbabilityMeasure_map hR.aemeasurable
    haveI : IsProbabilityMeasure (P.map fun z => R (swapData k z)) :=
      Measure.isProbabilityMeasure_map hRk.aemeasurable
    have h1 : (P.map R).real B = P.real (R ⁻¹' B) := by
      simp only [Measure.real, Measure.map_apply hR hB]
    have h2 : (P.map fun z => R (swapData k z)).real B = P.real ((fun z => R (swapData k z)) ⁻¹' B) := by
      simp only [Measure.real, Measure.map_apply hRk hB]
    have hbdd : BddAbove {r | ∃ A : Set (Fin (n + 1) → Fin (n + 1) → ℝ), MeasurableSet A ∧
        r = |(P.map R).real A - (P.map fun z => R (swapData k z)).real A|} := by
      refine ⟨1, ?_⟩
      rintro _ ⟨A, _, rfl⟩
      rw [abs_le]
      have a1 := measureReal_le_one (μ := P.map R) (s := A)
      have a2 := measureReal_le_one (μ := P.map fun z => R (swapData k z)) (s := A)
      have b1 := measureReal_nonneg (μ := P.map R) (s := A)
      have b2 := measureReal_nonneg (μ := P.map fun z => R (swapData k z)) (s := A)
      constructor <;> linarith
    have h3 := le_csSup hbdd ⟨B, hB, rfl⟩
    unfold tvDist
    rw [h1, h2] at h3
    have := le_abs_self (P.real (R ⁻¹' B) - P.real ((fun z => R (swapData k z)) ⁻¹' B))
    linarith

  obtain ⟨hp0, hp1, hpmax⟩ := weights w hw
  let p := normWeights w
  let R := jackResiduals alg t
  let G (k : Fin (n+1)) := {r : Fin (n+1) → Fin (n+1) → ℝ |
    (∑ j, if r j k < r k j then p j else 0) < 1-α}
  have hG k : MeasurableSet (G k) := by
    apply measurableSet_lt _ measurable_const
    apply Finset.measurable_sum
    intro j _
    apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_lt ((measurable_pi_apply k).comp (measurable_pi_apply j))
      ((measurable_pi_apply j).comp (measurable_pi_apply k))
  have det (r : Fin (n+1) → Fin (n+1) → ℝ) :
      1-2*α ≤ ∑ k, p k * (G k).indicator (fun _ => (1:ℝ)) r := by
    have hh := tournament p hp0 hp1 hα0 hα1 r
    have he : ∑ k, p k * (G k).indicator (fun _ => (1:ℝ)) r =
        ∑ k ∈ (tournamentStrangeSet p α r)ᶜ, p k := by
      have eqset : (tournamentStrangeSet p α r)ᶜ = Finset.univ.filter (fun k => r ∈ G k) := by
        ext k
        simp [G, tournamentStrangeSet, not_le, lt_sub_iff_add_lt]
      rw [eqset, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : r ∈ G k <;> simp [hk]
    have ht := Finset.sum_add_sum_compl (tournamentStrangeSet p α r) p
    change ∑ k, p k = 1 at hp1
    linarith
  have hint : ∀ k, Integrable (fun z => p k * (G k).indicator (fun _ => (1 : ℝ)) (R z)) P :=
    fun k => (((integrable_const (1 : ℝ)).indicator (hG k)).comp_measurable hR).const_mul (p k)
  have hA : 1 - 2*α ≤ ∑ k, p k * P.real (R ⁻¹' G k) := by
    calc 1 - 2*α = ∫ _z, (1 - 2*α) ∂P := by simp
      _ ≤ ∫ z, ∑ k, p k * (G k).indicator (fun _ => (1 : ℝ)) (R z) ∂P :=
          integral_mono (integrable_const _) (integrable_finset_sum _ fun k _ => hint k)
            (fun z => det (R z))
      _ = ∑ k, p k * P.real (R ⁻¹' G k) := by
          rw [integral_finset_sum _ fun k _ => hint k]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_const_mul]
          congr 1
          rw [show (fun z => (G k).indicator (fun _ => (1 : ℝ)) (R z)) =
            (R ⁻¹' G k).indicator (fun _ => (1 : ℝ)) from rfl]
          exact integral_indicator_one (hR (hG k))
  have hlast : ∀ z : Fin (n + 1) → X × ℝ, swapData (Fin.last n) z = z := by
    intro z; funext i; simp [swapData, swapIdx]
  have hB : ∑ k, p k * P.real (R ⁻¹' G k) ≤
      ∑ k, p k * P.real ((fun z => R (swapData k z)) ⁻¹' G k) + swapGap P w R := by
    unfold swapGap
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [hlast]
    have : ∑ i : Fin n, p i.castSucc * P.real (R ⁻¹' G i.castSucc) ≤
        ∑ i : Fin n, p i.castSucc * P.real ((fun z => R (swapData i.castSucc z)) ⁻¹' G i.castSucc) +
        ∑ i : Fin n, p i.castSucc *
          tvDist (P.map R) (P.map fun z => R (swapData i.castSucc z)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (tv P R hR _ _ (hG _)) (hp0 _)
    have e : (fun z => R z) ⁻¹' G (Fin.last n) = R ⁻¹' G (Fin.last n) := rfl
    rw [e]
    linarith
  have incl (k : Fin (n+1)) : ((fun z => R (swapData k z)) ⁻¹' G k) ⊆
      {z | (z (Fin.last n)).2 ∈ jackInterval alg t w α z k} := by
    intro z hz
    by_contra h
    have e := endpoints p hp0 hp1 _ _ _ h
    let r := R (swapData k z)
    change (∑ j, if r j k < r k j then p j else 0) < 1-α at hz
    apply (not_le_of_gt hz)
    apply e.trans
    rw [← Equiv.sum_comp (swapIdx k) (fun j => if r j k < r k j then p j else 0)]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j = Fin.last n
    · subst j
      simp [swapIdx]
    · simp only [if_neg hj]
      split_ifs with hbad hwin hwin
      · by_cases hkj : j = k
        · simpa [hkj, swapIdx] using hpmax k
        · simp [swapIdx, Equiv.swap_apply_of_ne_of_ne hkj hj]
      · exfalso
        apply hwin
        have hne : swapIdx k j ≠ k := by
          simpa [swapIdx, Equiv.swap_apply_eq_iff] using hj
        have hm := models z k j
        have hcomm : ltoModel alg t (swapData k z) k (swapIdx k j) =
            ltoModel alg t (swapData k z) (swapIdx k j) k := by simp [ltoModel, and_comm]
        simp only [r, R, jackResiduals, if_neg hne, if_neg hne.symm, hcomm, ← hm]
        simp only [swapData, swapIdx, Equiv.swap_apply_self, Equiv.swap_apply_left]
        apply beats _ _ _ (abs_nonneg _)
        simpa only [EReal.coe_lt_coe_iff, looSwapResidual] using hbad
      · exact hp0 _
      · rfl
  have hC := Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
    mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) (incl k)) (hp0 k))
  change 1-2*α-swapGap P w R ≤ ∑ k, p k * P.real {z | (z (Fin.last n)).2 ∈ jackInterval alg t w α z k}
  linarith

end ConformalBeyondExchangeability
