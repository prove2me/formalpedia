-- Prove2me | solution 1 for ssc_query_inclusion_exclusion
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:53.469116+00:00
-- url     : https://prove2.me/submissions/86de1d1f-bcdb-489a-9464-a84d46aac7e5

import Definitions.hex_9e.hex_cb.Def_SscFamilies
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset


theorem solution {n m : ℕ} (sets : Fin m → Finset (Fin n)) (W : Finset (Fin n))
    (J : Finset (Fin m)) (r : ℕ) :
    W.powerset.sum (fun D => (-1:ℤ)^D.card * ((J.filter
      (fun i => Disjoint D (sets i))).card.choose r : ℤ)) =
    (((J.powersetCard r).filter (fun T => W ⊆ Ssc.covered sets T)).card : ℤ) := by
  classical
  let choices := J.powersetCard r
  have filterChoices (D : Finset (Fin n)) :
      choices.filter (fun T => Disjoint D (Ssc.covered sets T)) =
      (J.filter (fun i => Disjoint D (sets i))).powersetCard r := by
    ext T
    simp only [choices, Finset.mem_filter, Finset.mem_powersetCard, Ssc.covered,
      Finset.disjoint_biUnion_right, Finset.subset_iff]
    constructor
    · rintro ⟨⟨hJ, hc⟩, hd⟩
      exact ⟨fun i hi => ⟨hJ hi, hd i hi⟩, hc⟩
    · rintro ⟨hall, hc⟩
      exact ⟨⟨fun _ hi => (hall hi).1, hc⟩, fun _ hi => (hall hi).2⟩
  have term (D : Finset (Fin n)) :
      (-1:ℤ)^D.card * ((J.filter (fun i => Disjoint D (sets i))).card.choose r : ℤ) =
        choices.sum (fun T => if Disjoint D (Ssc.covered sets T) then (-1:ℤ)^D.card else 0) := by
    rw [← Finset.sum_filter, filterChoices, Finset.sum_const, Finset.card_powersetCard,
      nsmul_eq_mul, mul_comm]
  have inner (T : Finset (Fin m)) :
      W.powerset.sum (fun D => if Disjoint D (Ssc.covered sets T) then (-1:ℤ)^D.card else 0) =
      if W ⊆ Ssc.covered sets T then 1 else 0 := by
    have eq : W.powerset.filter (fun D => Disjoint D (Ssc.covered sets T)) =
        (W \ Ssc.covered sets T).powerset := by
      ext D
      simp [Finset.subset_sdiff]
    rw [← Finset.sum_filter, eq, Finset.sum_powerset_neg_one_pow_card]
    simp only [Finset.sdiff_eq_empty_iff_subset]
  calc
    _ = W.powerset.sum (fun D => choices.sum (fun T =>
        if Disjoint D (Ssc.covered sets T) then (-1:ℤ)^D.card else 0)) :=
      Finset.sum_congr rfl (fun D _ => term D)
    _ = choices.sum (fun T => W.powerset.sum (fun D =>
        if Disjoint D (Ssc.covered sets T) then (-1:ℤ)^D.card else 0)) := Finset.sum_comm
    _ = choices.sum (fun T => if W ⊆ Ssc.covered sets T then (1:ℤ) else 0) :=
      Finset.sum_congr rfl (fun T _ => inner T)
    _ = _ := Finset.sum_boole _ _
