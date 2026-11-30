-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.DagCheck.codec_network
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:17:16.04851+00:00
-- url     : https://prove2.me/submissions/3ac81d8e-a393-44c2-81b4-edde46bf2bad

import Definitions.hex_f3.hex_71.Def_NetworkEquilibriumCLS_LinearNash_DagCheck

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.DagCheck LinearChoresCLS.Codec

theorem CK_encNat_ne (n : ℕ) : encNat n ≠ [] := by simp [encNat]

theorem CK_natsOf_spec (l : List ℕ) (r : List Bool) : natsOf (encList encNat l ++ r) = (l, r) :=
  listOf_spec natVal natRest encNat CK_encNat_ne natVal_spec natRest_spec l r

theorem CK_edgeVal (e : ℕ × ℕ × ℚ) (r : List Bool) : edgeVal (edgeEnc e ++ r) = e := by
  simp [edgeVal, edgeEnc, List.append_assoc, natVal_spec, natRest_spec, ratVal_spec]

theorem CK_edgeRest (e : ℕ × ℕ × ℚ) (r : List Bool) : edgeRest (edgeEnc e ++ r) = r := by
  simp [edgeRest, edgeEnc, List.append_assoc, natRest_spec, ratRest_spec]

theorem CK_plVal (e : ℕ × ℕ) (r : List Bool) : plVal (plEnc e ++ r) = e := by
  simp [plVal, plEnc, List.append_assoc, natVal_spec, natRest_spec]

theorem CK_plRest (e : ℕ × ℕ) (r : List Bool) : plRest (plEnc e ++ r) = r := by
  simp [plRest, plEnc, List.append_assoc, natRest_spec]

theorem CK_nparse_nprint (d : NData) (hd : (List.range d.1).length = d.1) :
    nparse (nprint d) = (d.1, d.2.1, d.2.2) := by
  obtain ⟨V, es, ps⟩ := d
  unfold nparse nprint
  simp only [List.append_assoc]
  rw [CK_natsOf_spec]
  rw [listOf_spec edgeVal edgeRest edgeEnc (fun b => by simp [edgeEnc, encNat]) CK_edgeVal CK_edgeRest]
  have := listOf_spec plVal plRest plEnc (fun b => by simp [plEnc, encNat]) CK_plVal CK_plRest ps []
  rw [List.append_nil] at this
  simp [this]

theorem solution (G : Network) :
    nparse (encNetwork G) = dataOf G ∧ nprint (dataOf G) = encNetwork G := by
  have h2 : nprint (dataOf G) = encNetwork G := by
    simp [nprint, dataOf, encNetwork, encList, List.ofFn_eq_map, List.flatMap_map, edgeEnc, plEnc,
      List.append_assoc]
  refine ⟨?_, h2⟩
  rw [← h2, CK_nparse_nprint _ (by simp)]
