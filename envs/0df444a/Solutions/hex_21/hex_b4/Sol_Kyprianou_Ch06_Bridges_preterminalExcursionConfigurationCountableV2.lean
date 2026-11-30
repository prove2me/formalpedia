-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.preterminalExcursionConfigurationCountableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:48:32.858293+00:00
-- url     : https://prove2.me/submissions/1b75b1a0-28b4-472b-b59d-1595a69945c1

import Mathlib.Topology.Order.Monotone
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Each indexed mark selects a disjoint nonempty inverse-clock interval. -/
theorem solution {Omega : Type}
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal) (w : Omega) :
    ({a : NNReal × ExcursionMarkV2 | 0 < a.1 ∧
      (a.1 : WithTop NNReal) < totalLocalTimeV2 L w ∧
      indexedExcursionV2 X L a.1 w = some a.2}).Countable := by
  let S : Set (NNReal × ExcursionMarkV2) := {a | 0 < a.1 ∧
    (a.1 : WithTop NNReal) < totalLocalTimeV2 L w ∧
    indexedExcursionV2 X L a.1 w = some a.2}
  let I (a : NNReal × ExcursionMarkV2) : Set (WithTop NNReal) :=
    Ioo (excursionInverseClockLeftV2 L a.1 w) (excursionInverseClockV2 L a.1 w)
  have hj (a : NNReal × ExcursionMarkV2) (ha : a ∈ S) :
      excursionInverseClockLeftV2 L a.1 w < excursionInverseClockV2 L a.1 w := by
    by_contra hn
    have h := ha.2.2
    simp [indexedExcursionV2, indexedExcursionDataV2, hn] at h
  have hsep (a b : NNReal × ExcursionMarkV2) (hb : b ∈ S) (hlt : a.1 < b.1) :
      excursionInverseClockV2 L a.1 w ≤ excursionInverseClockLeftV2 L b.1 w := by
    rw [excursionInverseClockLeftV2, if_neg (ne_of_gt hb.1)]
    exact le_sSup ⟨a.1, hlt, rfl⟩
  apply Set.PairwiseDisjoint.countable_of_nonempty_interior (s := I)
  · intro a ha b hb hab
    have hne : a.1 ≠ b.1 := by
      intro h
      apply hab
      apply Prod.ext h
      exact Option.some.inj (ha.2.2.symm.trans (h ▸ hb.2.2))
    change Disjoint (I a) (I b)
    rw [Set.disjoint_left]
    intro r hra hrb
    rcases lt_or_gt_of_ne hne with h | h
    · exact (not_lt_of_ge ((hsep a b hb h).trans hrb.1.le)) hra.2
    · exact (not_lt_of_ge ((hsep b a ha h).trans hra.1.le)) hrb.2
  · intro a ha
    rw [show I a = Ioo _ _ from rfl, isOpen_Ioo.interior_eq]
    obtain ⟨r, hr₁, hr₂⟩ := exists_between (hj a ha)
    exact ⟨r, hr₁, hr₂⟩
