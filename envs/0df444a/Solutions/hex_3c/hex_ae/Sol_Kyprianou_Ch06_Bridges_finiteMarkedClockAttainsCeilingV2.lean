-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.finiteMarkedClockAttainsCeilingV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:47:14.562913+00:00
-- url     : https://prove2.me/submissions/d2d307df-4d29-4fa3-8e8f-bcc6d18d2973

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open MeasureTheory Filter Set
open scoped NNReal ENNReal BigOperators
open Kyprianou.Ch06
set_option autoImplicit false

/-- A finite clock whose discrete contact count is marked by divergent
nonnegative partial sums must attain its ceiling. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (marks : Nat → Omega → NNReal)
    (w : Omega)
    (hcount : ∀ t : NNReal, ∃ h : Set.Finite
      {u : NNReal | 0 < u ∧ u ≤ t ∧ X u w = runningMaximum X u w},
      L t w = ∑ i ∈ Finset.range (h.toFinset.card + 1), marks i w)
    (hdiv : ∀ b : NNReal, ∃ n : Nat,
      b < ∑ i ∈ Finset.range n, marks i w)
    (hfin : totalLocalTimeV2 L w ≠ ⊤) :
    ∃ T : NNReal, ∀ t, L t w ≤ L T w := by
  classical
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hfin
  obtain ⟨n, hn⟩ := hdiv b
  have hbound (t : NNReal) : L t w ≤ b := by
    have h := le_iSup (fun u => (L u w : WithTop NNReal)) t
    change (L t w : WithTop NNReal) ≤ totalLocalTimeV2 L w at h
    rw [← hb] at h
    exact WithTop.coe_le_coe.mp h
  let C (t : NNReal) := {u : NNReal | 0 < u ∧ u ≤ t ∧
    X u w = runningMaximum X u w}
  let hF (t : NNReal) : (C t).Finite := Classical.choose (hcount t)
  let N (t : NNReal) := (hF t).toFinset.card + 1
  have hL (t : NNReal) : L t w = ∑ i ∈ Finset.range (N t), marks i w :=
    Classical.choose_spec (hcount t)
  have hsum {a c : Nat} (hac : a ≤ c) :
      (∑ i ∈ Finset.range a, marks i w) ≤ ∑ i ∈ Finset.range c, marks i w :=
    Finset.sum_le_sum_of_subset_of_nonneg ((fun i hi => Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hac)))
      (fun _ _ _ => zero_le)
  have hN (t : NNReal) : N t < n := by
    by_contra! h
    exact (not_lt_of_ge ((hsum h).trans (hL t ▸ hbound t))) hn
  let S := range N
  have hne : S.Nonempty := ⟨N 0, 0, rfl⟩
  have hbd : BddAbove S := ⟨n, by rintro _ ⟨t,rfl⟩; exact (hN t).le⟩
  have hmax : sSup S ∈ S := Nat.sSup_mem hne hbd
  obtain ⟨T, hT⟩ := hmax
  refine ⟨T, fun t => ?_⟩
  rw [hL, hL]
  exact hsum ((le_csSup hbd (mem_range_self t)).trans_eq hT.symm)
