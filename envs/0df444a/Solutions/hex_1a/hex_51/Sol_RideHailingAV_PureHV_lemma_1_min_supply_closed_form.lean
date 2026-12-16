-- Prove2me | solution 1 for RideHailingAV.PureHV.lemma_1_min_supply_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:42:30.545047+00:00
-- url     : https://prove2.me/submissions/1824e375-7eb5-46c8-a9ec-1fa25153f45a

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.MonotoneContinuity
import Definitions.hex_89.hex_e6.Def_RideHailingAV_PureHV_Market
import Definitions.hex_23.hex_ea.Def_RideHailingAV_PureHV_minSupply
import Definitions.hex_35.hex_7d.Def_RideHailingAV_PureHV_aTilde

open RideHailingAV.PureHV
set_option autoImplicit false

private theorem lineInf (c : ℝ) :
    sInf ((fun s : ℝ => s + c) '' Set.Ioi 0) = c := by
  let A := (fun s : ℝ => s + c) '' Set.Ioi 0
  have hb : ∀ z ∈ A, c ≤ z := by
    rintro _ ⟨s,hs,rfl⟩
    exact le_add_of_nonneg_left (le_of_lt hs)
  have hn : A.Nonempty := ⟨1 + c, 1, (show (0:ℝ) < 1 from zero_lt_one), rfl⟩
  apply le_antisymm _ (le_csInf hn hb)
  by_contra! h
  change c < sInf A at h
  have hx := half_pos (sub_pos.mpr h)
  have hy : sInf A ≤ (sInf A - c)/2 + c := csInf_le ⟨c,hb⟩ ⟨_,hx,rfl⟩
  linarith

private theorem tangent {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    1 + r * (1 - s/t) ≤ s ^ (-r) / t ^ (-r) := by
  have h := div_pos hs ht
  rw [← Real.div_rpow hs.le ht.le, Real.rpow_def_of_pos h]
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) hr.le
  linarith only [hl, Real.add_one_le_exp (Real.log (s/t) * -r)]

private theorem minCost {r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    ∃ t : ℝ, 0 < t ∧ t + z * t ^ (-r) =
      (r ^ (1 / (r + 1)) + r ^ (-r / (r + 1))) * z ^ (1 / (r + 1)) ∧
      ∀ s : ℝ, 0 < s → t + z * t ^ (-r) ≤ s + z * s ^ (-r) := by
  let e := 1 / (r + 1)
  let f := -r / (r + 1)
  let t := r ^ e * z ^ e
  let q := r ^ f * z ^ e
  have ht : 0 < t := mul_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hz _)
  have hq : 0 < q := mul_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hz _)
  have hrs : 0 < r + 1 := by linarith
  have hef : e = f + 1 := by
    unfold e f
    field_simp
    ring
  have htq : t = q * r := by
    change r ^ e * z ^ e = r ^ f * z ^ e * r
    conv_lhs => lhs; rw [hef, Real.rpow_add_one hr.ne']
    ring
  have heq : q = z * t ^ (-r) := by
    have hfe : e * (-r) = f := by unfold e f; ring
    change r ^ f * z ^ e = z * (r ^ e * z ^ e) ^ (-r)
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hr _).le (Real.rpow_pos_of_pos hz _).le,
        ← Real.rpow_mul hr.le, ← Real.rpow_mul hz.le, hfe]
    conv_lhs => rhs; rw [hef, Real.rpow_add_one hz.ne']
    ring
  refine ⟨t,ht,?_,?_⟩
  · rw [← heq, add_mul]
  intro s hs
  have hi := mul_le_mul_of_nonneg_left (tangent hr hs ht) hq.le
  have h1 : q * (1 + r * (1 - s/t)) = q + t - s := by
    rw [mul_add, mul_one, ← mul_assoc q r, ← htq]
    field_simp
    ring
  have h2 : q * (s ^ (-r) / t ^ (-r)) = z * s ^ (-r) := by
    rw [heq]
    have hp := Real.rpow_pos_of_pos ht (-r)
    field_simp
  rw [h1,h2] at hi
  rw [← heq]
  linarith only [hi]

private theorem closedCore (M : Market) (ha : 0 < M.a) (hr0 : 0 ≤ M.r)
    (d : ℝ) (hd : 0 ≤ d) :
    minSupply M d = aTilde M * d ^ (1 / (M.r + 1)) + M.t2 * d ∧
      (0 < M.r → 0 < d →
        ∃ s : ℝ, 0 < s ∧ s + d * (M.a * s ^ (-M.r) + M.t2) = minSupply M d) := by
  rcases hd.eq_or_lt with he | hd
  · subst d
    have hp : 0 < 1 / (M.r + 1) := one_div_pos.mpr (by linarith)
    refine ⟨?_, fun _ h => (lt_irrefl _ h).elim⟩
    rw [Real.zero_rpow hp.ne']
    simp [minSupply]
  rcases hr0.eq_or_lt with he | hr
  · have h0 : M.r = 0 := he.symm
    refine ⟨?_, fun h => (h.ne he).elim⟩
    have heq : minSupply M d = d * (M.a + M.t2) := by
      simp only [minSupply, h0, neg_zero, Real.rpow_zero, mul_one]
      exact lineInf _
    rw [heq]
    simp [aTilde, h0]
    ring
  obtain ⟨t,ht,hval,hopt⟩ := minCost hr (mul_pos ha hd)
  let cost := fun s : ℝ => s + d * (M.a * s ^ (-M.r) + M.t2)
  have hcost (s : ℝ) : cost s = s + (M.a*d) * s ^ (-M.r) + M.t2*d := by
    unfold cost
    ring
  have hb : ∀ z ∈ cost '' Set.Ioi 0, cost t ≤ z := by
    rintro _ ⟨s,hs,rfl⟩
    rw [hcost,hcost]
    exact add_le_add_left (hopt s hs) _
  have hmem : cost t ∈ cost '' Set.Ioi 0 := ⟨t,ht,rfl⟩
  have heq : minSupply M d = cost t :=
    le_antisymm (csInf_le ⟨cost t,hb⟩ hmem) (le_csInf ⟨_,hmem⟩ hb)
  refine ⟨?_, fun _ _ => ⟨t, ht, heq.symm⟩⟩
  rw [heq, hcost, hval, Real.mul_rpow ha.le hd.le]
  unfold aTilde
  ring

theorem solution (M : Market) (ha : 0 < M.a) (hr0 : 0 ≤ M.r)
    (_hr1 : M.r < 1) (_ht2 : 0 < M.t2) (d : ℝ) (hd : 0 ≤ d) :
    minSupply M d = aTilde M * d ^ (1 / (M.r + 1)) + M.t2 * d ∧
      (0 < M.r → 0 < d →
        ∃ s : ℝ, 0 < s ∧ s + d * (M.a * s ^ (-M.r) + M.t2) = minSupply M d) :=
  closedCore M ha hr0 d hd
