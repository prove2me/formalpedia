-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise717.gMap_isComputable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:25.431274+00:00
-- url     : https://prove2.me/submissions/9b94e895-f6fc-4748-abf1-35aba2e8c4e5

import Definitions.hex_8b.hex_48.Def_Scott1980_Neighborhood_Exercise717
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_6d.hex_ed.Def_Scott1980_Neighborhood_Proposition77
import Definitions.hex_37.hex_2c.Def_Scott1980_Neighborhood_Exercise717Part2
import Theorems.hex_a8.hex_40.Thm_Scott1980_Neighborhood_Exercise717_gMap_rel
import Theorems.hex_1e.hex_0d.Thm_Scott1980_Neighborhood_Exercise717_primrec_gStep
import Theorems.hex_bb.hex_e4.Thm_Scott1980_Neighborhood_Exercise717_gEval_sound
import Theorems.hex_c7.hex_66.Thm_Scott1980_Neighborhood_Exercise717_gEval_complete
import Theorems.hex_39.hex_e3.Thm_Domain_Recursive_REPred_and
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_de.hex_eb.Thm_Domain_Recursive_REPred_of_iff
import Theorems.hex_81.hex_58.Thm_Domain_Recursive_REPred_proj
import Theorems.hex_ce.hex_87.Thm_Domain_Recursive_RecDecidable_and
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_c2.hex_b0.Thm_Domain_Recursive_RecDecidable_of_iff
import Theorems.hex_44.hex_36.Thm_Domain_Recursive_RecDecidable_re
import Theorems.hex_17.hex_85.Thm_Domain_Recursive_isOne_one
import Theorems.hex_8d.hex_3d.Thm_Domain_Recursive_isOne_zero
import Theorems.hex_94.hex_b1.Thm_Domain_Recursive_natEqChar_eq_one_iff
import Theorems.hex_73.hex_d8.Thm_P2M_Domain_Recursive_RecDecidable__re_27223779b715
import Theorems.hex_89.hex_50.Thm_P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
import Theorems.hex_19.hex_76.Thm_Scott1980_Neighborhood_ApproximableMap_comp_rel
import Theorems.hex_74.hex_10.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_rel
import Theorems.hex_3a.hex_38.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_succ
import Theorems.hex_5f.hex_44.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_zero
import Theorems.hex_fe.hex_9c.Thm_Scott1980_Neighborhood_ApproximableMap_mem_fixElement
import Theorems.hex_b2.hex_d7.Thm_Scott1980_Neighborhood_ApproximableMap_mem_toElementMap
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_4c.hex_91.Thm_Scott1980_Neighborhood_ComputablePresentation_eq_computable
import Theorems.hex_f6.hex_08.Thm_Scott1980_Neighborhood_Exercise722_capNonempty_iff_consistent
import Theorems.hex_f6.hex_35.Thm_Scott1980_Neighborhood_Exercise722_catEps_accept
import Theorems.hex_14.hex_50.Thm_Scott1980_Neighborhood_Exercise722_catEps_start
import Theorems.hex_6f.hex_ef.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inl_none
import Theorems.hex_f4.hex_6d.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inl_some
import Theorems.hex_57.hex_b3.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inr_none
import Theorems.hex_81.hex_62.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inr_some
import Theorems.hex_2b.hex_c6.Thm_Scott1980_Neighborhood_Exercise722_consistentB_iff
import Theorems.hex_47.hex_92.Thm_Scott1980_Neighborhood_Exercise722_denote_emptyExpr
import Theorems.hex_06.hex_0a.Thm_Scott1980_Neighborhood_Exercise722_sigmaDFA_accepts
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
import Theorems.hex_c5.hex_d2.Thm_Scott1980_Neighborhood_Proposition77_pairSharpMap_rel
import Theorems.hex_46.hex_14.Thm_Scott1980_Neighborhood_Proposition77_proj0Map_rel
import Theorems.hex_f3.hex_ad.Thm_Scott1980_Neighborhood_Proposition77_proj1Map_rel
import Theorems.hex_a3.hex_e0.Thm_Scott1980_Neighborhood_sumPresentation_X
attribute [local simp] Domain.Recursive.isOne_one
attribute [local simp] Domain.Recursive.isOne_zero
attribute [local simp] Domain.Recursive.natEqChar_eq_one_iff
attribute [local simp] P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.comp_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.idMap_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_succ
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_zero
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_fixElement
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_toElementMap
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap
attribute [local simp] Scott1980.Neighborhood.Exercise722.capNonempty_iff_consistent
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_accept
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_start
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inl_none
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inl_some
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inr_none
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inr_some
attribute [local simp] Scott1980.Neighborhood.Exercise722.consistentB_iff
attribute [local simp] Scott1980.Neighborhood.Exercise722.denote_emptyExpr
attribute [local simp] Scott1980.Neighborhood.Exercise722.sigmaDFA_accepts
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal
attribute [local simp] Scott1980.Neighborhood.Proposition77.pairSharpMap_rel
attribute [local simp] Scott1980.Neighborhood.Proposition77.proj0Map_rel
attribute [local simp] Scott1980.Neighborhood.Proposition77.proj1Map_rel
attribute [local simp] Scott1980.Neighborhood.sumPresentation_X


attribute [local simp] Scott1980.Neighborhood.Exercise717.gMap_rel

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Example61 Exercise510 Proposition77
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
open Scott1980.Neighborhood.Exercise717
variable {u : ApproximableMap D E} {v : ApproximableMap (prod E E) E}
namespace Scott1980.Neighborhood.Exercise717
theorem _root_.solution (hD : ∀ X, D.mem X → X.Nonempty)
    (P : ComputablePresentation D) (Q : ComputablePresentation E)
    (hu : IsComputableMap P Q u)
    (hv : IsComputableMap (prodPresentation Q Q) Q v) :
    IsComputableMap (dsharpPresentation P hD) Q (gMap u v hD) := by
  obtain ⟨qU, hqU, hqUe⟩ := hu
  obtain ⟨fU, hfUp, hfUe⟩ := hqU
  obtain ⟨qV, hqV, hqVe⟩ := hv
  obtain ⟨fV, hfVp, hfVe⟩ := hqV
  obtain ⟨fe, hfep, hfee⟩ := Q.eq_computable
  have hMidx : Q.X Q.masterIdx = E.master := Q.masterIdx_spec
  have hEq : ∀ m, fe (Nat.pair m Q.masterIdx) = 1 ↔ Q.X m = E.master := by
    intro m
    have h := hfee (Nat.pair m Q.masterIdx)
    simp only [unpair_pair_fst, unpair_pair_snd] at h
    rw [hMidx] at h; exact h.symm
  have hU : ∀ a m, (∃ i, fU (Nat.pair i (Nat.pair a m)) = 1) ↔ u.rel (P.X a) (Q.X m) := by
    intro a m
    have h := hqUe (Nat.pair a m)
    simp only [unpair_pair_fst, unpair_pair_snd] at h
    rw [h]; exact exists_congr fun i => (hfUe (Nat.pair i (Nat.pair a m))).symm
  have hV : ∀ k1 k2 m, (∃ i, fV (Nat.pair i (Nat.pair (Nat.pair k1 k2) m)) = 1) ↔
      v.rel (prodNbhd (Q.X k1) (Q.X k2)) (Q.X m) := by
    intro k1 k2 m
    have h := hqVe (Nat.pair (Nat.pair k1 k2) m)
    simp only [prodPresentation_X, unpair_pair_fst, unpair_pair_snd] at h
    rw [h]; exact exists_congr fun i => (hfVe (Nat.pair i (Nat.pair (Nat.pair k1 k2) m))).symm
  -- The certificate body is recursively decidable, hence its existential projection is r.e.
  have hgEval : Nat.Primrec (gEval fe fU fV Q.masterIdx) :=
    primrec_gOf (primrec_gStep fe fU fV Q.masterIdx hfep hfUp hfVp)
  have hidx : Nat.Primrec (fun s : ℕ => Nat.pair s.unpair.2.unpair.1 s.unpair.1) :=
    (Nat.Primrec.left.comp Nat.Primrec.right).pair Nat.Primrec.left
  have hp1 : RecDecidable (fun s : ℕ =>
      (gEval fe fU fV Q.masterIdx (Nat.pair s.unpair.2.unpair.1 s.unpair.1)).unpair.1 = 1) :=
    ⟨_, Nat.Primrec.left.comp (hgEval.comp hidx), fun _ => Iff.rfl⟩
  have hg2 : Nat.Primrec (fun s : ℕ => Nat.pair s.unpair.1.unpair.1 s.unpair.2.unpair.2) :=
    (Nat.Primrec.left.comp Nat.Primrec.left).pair (Nat.Primrec.right.comp Nat.Primrec.right)
  have hp2 : RecDecidable (fun s : ℕ => Q.X s.unpair.1.unpair.1 = Q.X s.unpair.2.unpair.2) :=
    RecDecidable.of_iff (fun s => by simp only [unpair_pair_fst, unpair_pair_snd])
      (Q.eq_computable.comp hg2)
  have hbase : REPred (fun s : ℕ =>
      (gEval fe fU fV Q.masterIdx (Nat.pair s.unpair.2.unpair.1 s.unpair.1)).unpair.1 = 1
        ∧ Q.X s.unpair.1.unpair.1 = Q.X s.unpair.2.unpair.2) := (hp1.and hp2).re
  unfold IsComputableMap REPred₂
  refine REPred.of_iff (fun t => ?_) (REPred.proj hbase)
  simp only [unpair_pair_fst, unpair_pair_snd]
  constructor
  · intro hg
    obtain ⟨cert, hok, heq⟩ :=
      gEval_complete fe fU fV Q.masterIdx hD P Q hEq hMidx hU hV t.unpair.1 (Q.X t.unpair.2) hg
    exact ⟨cert, hok, heq⟩
  · rintro ⟨cert, hok, heq⟩
    have hsound := gEval_sound fe fU fV Q.masterIdx P Q hEq hU hV t.unpair.1 cert hok
    rw [heq] at hsound
    exact hsound
end Scott1980.Neighborhood.Exercise717
