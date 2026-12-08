-- Prove2me | solution 1 for PPSLattice.smudgedEncoding_uniform_event_gap
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T22:34:11.665859+00:00
-- url     : https://prove2.me/submissions/f050e79e-3933-4ba8-8510-740683c93b32

import Mathlib
import Definitions.hex_af.hex_4c.Def_PPSLattice_uniformZq

open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice

/-- The acceptance probability of a Boolean test under a finite uniform law is its
accepting cardinality divided by the total cardinality. -/
theorem uniformFinset_test_probability {α : Type} (s : Finset α) (hs : s.Nonempty)
    (test : α → Bool) :
    (((PMF.uniformOfFinset s hs).map test) true).toReal =
      ((s.filter fun x => test x = true).card : ℝ) / s.card := by
  classical
  let accepted := s.filter fun x => test x = true
  rw [PMF.map_apply]
  rw [tsum_eq_sum (s := accepted)]
  · have hs' (x : α) (hx : x ∈ accepted) :
        PMF.uniformOfFinset s hs x = (s.card : ℝ≥0∞)⁻¹ := by
      rw [PMF.uniformOfFinset_apply, if_pos (Finset.mem_filter.mp hx).1]
    have hsum :
        (∑ x ∈ accepted, if true = test x then PMF.uniformOfFinset s hs x else 0) =
          ∑ _ ∈ accepted, (s.card : ℝ≥0∞)⁻¹ := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [if_pos (Finset.mem_filter.mp hx).2.symm, hs' x hx]
    have hrewrite : (∑ x ∈ accepted, if true = test x
          then PMF.uniformOfFinset s hs x else 0).toReal =
          (∑ _ ∈ accepted, (s.card : ℝ≥0∞)⁻¹).toReal := congrArg ENNReal.toReal hsum
    calc
      _ = (∑ _ ∈ accepted, (s.card : ℝ≥0∞)⁻¹).toReal := by
        convert hrewrite using 1
        congr 1
        apply Finset.sum_congr rfl
        intro x hx
        have htest := (Finset.mem_filter.mp hx).2.symm
        simp only [if_pos htest]
      _ = _ := by
        simp [accepted,Finset.sum_const,nsmul_eq_mul,ENNReal.toReal_mul,
          ENNReal.toReal_inv,div_eq_mul_inv]
  · intro x h
    split
    · rename_i htest
      have hn : x ∉ s := fun hmem => h (Finset.mem_filter.mpr ⟨hmem,htest.symm⟩)
      rw [PMF.uniformOfFinset_apply, if_neg hn]
    · rfl

/-- Restricting a uniform law to a nonempty subset changes each Boolean acceptance
probability by at most the discarded fraction. -/
theorem uniformFinset_subset_bias {α : Type} [DecidableEq α] (s t : Finset α)
    (hs : s.Nonempty) (ht : t.Nonempty) (hst : s ⊆ t) (test : α → Bool) :
    |(((PMF.uniformOfFinset s hs).map test) true).toReal -
        (((PMF.uniformOfFinset t ht).map test) true).toReal| ≤
      ((t.card : ℝ) - s.card) / t.card := by
  classical
  let sf := s.filter fun x => test x = true
  let tf := t.filter fun x => test x = true
  have hsub : sf ⊆ tf := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨hst (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  have hdiff : tf \ sf ⊆ t \ s := by
    intro x hx
    have hh := Finset.mem_sdiff.mp hx
    have hm := Finset.mem_filter.mp hh.1
    exact Finset.mem_sdiff.mpr ⟨hm.1, fun h => hh.2 (Finset.mem_filter.mpr ⟨h,hm.2⟩)⟩
  have sf_pos : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have tf_pos : (0 : ℝ) < t.card := by exact_mod_cast Finset.card_pos.mpr ht
  have hCard : (s.card : ℝ) ≤ t.card := by exact_mod_cast Finset.card_le_card hst
  have hWidth : (sf.card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hLo : (sf.card : ℝ) ≤ tf.card := by exact_mod_cast Finset.card_le_card hsub
  have hB : (tf.card : ℝ) - sf.card ≤ (t.card : ℝ) - s.card := by
    have h : ((tf \ sf).card : ℝ) ≤ (t \ s).card := by
      exact_mod_cast Finset.card_le_card hdiff
    have hNum : ((tf \ sf).card : ℝ) + sf.card = tf.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
    have hDen : ((t \ s).card : ℝ) + s.card = t.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hst
    linarith
  rw [uniformFinset_test_probability s hs test,uniformFinset_test_probability t ht test]
  change |(sf.card : ℝ) / s.card - (tf.card : ℝ) / t.card| ≤ _
  have hfirst : 0 ≤ (sf.card : ℝ) / s.card * ((t.card : ℝ)-s.card) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hCard)
  have hfirst_le : (sf.card : ℝ) / s.card * ((t.card : ℝ)-s.card) ≤
      (t.card : ℝ)-s.card :=
    mul_le_of_le_one_left (sub_nonneg.mpr hCard) ((div_le_one sf_pos).2 hWidth)
  have hsecond : 0 ≤ (tf.card : ℝ)-sf.card := sub_nonneg.mpr hLo
  have he :
      (sf.card : ℝ) / s.card - (tf.card : ℝ) / t.card =
        ((sf.card : ℝ) / s.card * ((t.card : ℝ)-s.card) - ((tf.card : ℝ)-sf.card)) / t.card := by
    field_simp
    ring
  rw [he,abs_div,abs_of_pos tf_pos]
  apply div_le_div_of_nonneg_right _ tf_pos.le
  rw [abs_le]
  constructor <;> linarith

end PPSLattice

namespace PPSLattice

/-- Combining an independent quotient and residue gives an exactly uniform
representative in the largest initial segment consisting of complete blocks. -/
theorem uniformQuotientResidue (q k : ℕ) (hq : 0 < q) (hk : 0 < k) :
    (MinSumClust.unifOr (Finset.range k) (0 : ℕ)).bind
        (fun r => (MinSumClust.unifOr (Finset.range q) (0 : ℕ)).map fun v => v + q*r) =
      MinSumClust.unifOr (Finset.range (k*q)) 0 := by
  classical
  have hq' : (Finset.range q).Nonempty := ⟨0, Finset.mem_range.mpr hq⟩
  have hk' : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr hk⟩
  have hp' : (Finset.range (k*q)).Nonempty := ⟨0,Finset.mem_range.mpr (Nat.mul_pos hk hq)⟩
  unfold MinSumClust.unifOr
  rw [dif_pos hq', dif_pos hk', dif_pos hp']
  ext x
  rw [PMF.bind_apply, PMF.uniformOfFinset_apply]
  simp only [Finset.mem_range, Finset.card_range]
  have inner (r : ℕ) :
      ((PMF.uniformOfFinset (Finset.range q) hq').map (fun v => v + q*r)) x =
        if x/q = r then (q : ℝ≥0∞)⁻¹ else 0 := by
    rw [PMF.map_apply]
    have hUnique (v : ℕ) (hv : v < q) (he : x = v + q*r) :
        x/q = r ∧ x%q = v := by
      rw [he, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hv, zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
      exact ⟨rfl,rfl⟩
    by_cases h : x/q = r
    · rw [if_pos h, tsum_eq_single (x%q)]
      · have he : x = x%q + q*r := by
          rw [← h, Nat.mod_add_div]
        rw [if_pos he, PMF.uniformOfFinset_apply, Finset.card_range,
          if_pos (Finset.mem_range.mpr (Nat.mod_lt _ hq))]
      · intro v hv
        rw [PMF.uniformOfFinset_apply]
        split
        · rename_i he
          split
          · rename_i hvq
            exact (hv (hUnique v (Finset.mem_range.mp hvq) he).2.symm).elim
          · rfl
        · rfl
    · rw [if_neg h]
      calc
        _ = ∑' _ : ℕ, (0 : ℝ≥0∞) := by
          apply tsum_congr
          intro v
          rw [PMF.uniformOfFinset_apply]
          split
          · rename_i he
            split
            · rename_i hvq
              exact (h (hUnique v (Finset.mem_range.mp hvq) he).1).elim
            · rfl
          · rfl
        _ = _ := tsum_zero
  simp only [inner]
  rw [tsum_eq_single (x/q)]
  · rw [if_pos rfl, PMF.uniformOfFinset_apply, Finset.card_range]
    have hlt : x/q < k ↔ x < k*q := Nat.div_lt_iff_lt_mul hq
    simp only [Finset.mem_range, hlt]
    split
    · rw [← ENNReal.mul_inv, ← Nat.cast_mul] <;> simp
    · rw [zero_mul]
  · intro r hr
    have h : x/q ≠ r := Ne.symm hr
    simp only [if_neg h, mul_zero]

/-- Remark 4.9. At width `⌈log₂ q⌉ + λ` the encoded uniform field element,
including its quotient coin, has Boolean test bias at most `2⁻λ`. The test
may itself apply any fixed-width bit encoding before checking the result. -/
theorem _root_.solution (q lam : ℕ) (hq : 0 < q) (test : ℕ → Bool) :
    let width := Nat.clog 2 q + lam
    let k := 2^width/q
    let coded := (MinSumClust.unifOr (Finset.range k) (0 : ℕ)).bind
      fun r => (MinSumClust.unifOr (Finset.range q) (0 : ℕ)).map fun v => v + q*r
    |((coded.map test) true).toReal -
      (((MinSumClust.unifOr (Finset.range (2^width)) (0 : ℕ)).map test) true).toReal|
      ≤ ((2 : ℝ)^lam)⁻¹ := by
  dsimp only
  let width := Nat.clog 2 q + lam
  let k := 2^width/q
  have hLog : q ≤ 2^(Nat.clog 2 q) := Nat.le_pow_clog (by decide) _
  have hPow : q ≤ 2^width := hLog.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hk : 0 < k := Nat.div_pos hPow hq
  rw [uniformQuotientResidue q k hq hk]
  have hp : (Finset.range (k*q)).Nonempty := ⟨0,Finset.mem_range.mpr (Nat.mul_pos hk hq)⟩
  have hw : (Finset.range (2^width)).Nonempty := ⟨0,Finset.mem_range.mpr (by positivity)⟩
  unfold MinSumClust.unifOr
  rw [dif_pos hp, dif_pos hw]
  have hsub : Finset.range (k*q) ⊆ Finset.range (2^width) :=
    Finset.range_subset_range.mpr (Nat.div_mul_le_self _ _)
  have hb := uniformFinset_subset_bias _ _ hp hw hsub test
  simp only [Finset.card_range] at hb
  refine hb.trans ?_
  have hremNat : 2^width = k*q + 2^width % q := by
    dsimp only [k]
    rw [Nat.mul_comm (2^width / q) q, Nat.add_comm, Nat.mod_add_div]
  have hrem : (2 : ℝ)^width = ((k*q : ℕ) : ℝ) + ((2^width % q : ℕ) : ℝ) := by
    exact_mod_cast hremNat
  have hlt : ((2^width % q : ℕ) : ℝ) ≤ q := by
    exact_mod_cast (Nat.mod_lt (2^width) hq).le
  have hqR : (q : ℝ) ≤ 2^(Nat.clog 2 q) := by exact_mod_cast hLog
  rw [div_le_iff₀ (by positivity)]
  have hcancel : ((2 : ℝ)^lam)⁻¹ * (2 : ℝ)^width = 2^(Nat.clog 2 q) := by
    dsimp only [width]
    rw [pow_add, ← mul_assoc, mul_comm ((2^lam : ℝ)⁻¹), mul_assoc,
      inv_mul_cancel₀ (by positivity), mul_one]
  push_cast
  push_cast at hrem
  rw [hcancel]
  linarith [hlt.trans hqR]

end PPSLattice

#print axioms solution
