-- Prove2me | solution 1 for ssc_canonical_downward
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:31.543478+00:00
-- url     : https://prove2.me/submissions/94643594-3ba9-4272-8b0d-85021e0c0c9c

import Definitions.hex_9e.hex_cb.Def_SscFamilies


theorem solution {n m : ℕ} (sets : Fin m → Finset (Fin n)) {S T : Finset (Fin m)}
    (hS : Ssc.canonical sets S) (hTS : T ⊆ S) : Ssc.canonical sets T := by
  intro R hR
  have whole : Ssc.covered sets (R ∪ (S \ T)) = Ssc.covered sets S := by
    have eq : R.biUnion sets = T.biUnion sets := hR
    unfold Ssc.covered
    rw [Finset.union_biUnion, eq, ← Finset.union_biUnion, Finset.union_sdiff_of_subset hTS]
  let w : Fin m → ℕ := Ssc.indexWeight
  change T.sum w ≤ R.sum w
  have optimal : S.sum w ≤ (R ∪ (S \ T)).sum w := hS _ whole
  have overlap : (R ∪ (S \ T)).sum w + (R ∩ (S \ T)).sum w =
      R.sum w + (S \ T).sum w := Finset.sum_union_inter
  have split : (S \ T).sum w + T.sum w = S.sum w := Finset.sum_sdiff hTS
  omega
