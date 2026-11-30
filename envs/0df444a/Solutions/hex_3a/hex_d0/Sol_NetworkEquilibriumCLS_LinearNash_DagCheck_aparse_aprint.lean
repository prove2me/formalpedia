-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.DagCheck.aparse_aprint
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:20:35.669922+00:00
-- url     : https://prove2.me/submissions/9e11ff54-0943-45a2-a116-3d9d7c35142d

import Definitions.hex_f3.hex_71.Def_NetworkEquilibriumCLS_LinearNash_DagCheck

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.DagCheck LinearChoresCLS.Codec

theorem CK_encNat_ne (n : ℕ) : encNat n ≠ [] := by simp [encNat]

theorem CK_natsOf_spec (l : List ℕ) (r : List Bool) : natsOf (encList encNat l ++ r) = (l, r) :=
  listOf_spec natVal natRest encNat CK_encNat_ne natVal_spec natRest_spec l r

theorem CK_entryEnc_ne (en : List ℕ × ℚ) : entryEnc en ≠ [] := by
  simp [entryEnc, encList, encNat]

theorem CK_entryVal (en : List ℕ × ℚ) (r : List Bool) : entryVal (entryEnc en ++ r) = en := by
  simp [entryVal, entryEnc, List.append_assoc, CK_natsOf_spec, ratVal_spec]

theorem CK_entryRest (en : List ℕ × ℚ) (r : List Bool) : entryRest (entryEnc en ++ r) = r := by
  simp [entryRest, entryEnc, List.append_assoc, CK_natsOf_spec, ratRest_spec]

theorem CK_entriesOf (l : List (List ℕ × ℚ)) (r : List Bool) :
    entriesOf (encList entryEnc l ++ r) = (l, r) :=
  listOf_spec entryVal entryRest entryEnc CK_entryEnc_ne CK_entryVal CK_entryRest l r

theorem solution (a : AData) : aparse (aprint a) = a := by
  unfold aparse aprint
  have := listOf_spec (fun w => (entriesOf w).1) (fun w => (entriesOf w).2) (encList entryEnc)
    (fun b => by simp [encList, encNat]) (fun b r => by simp [CK_entriesOf])
    (fun b r => by simp [CK_entriesOf]) a []
  rw [List.append_nil] at this
  rw [this]
