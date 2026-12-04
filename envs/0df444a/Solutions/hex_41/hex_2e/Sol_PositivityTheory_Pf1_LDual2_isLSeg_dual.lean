-- Prove2me | solution 1 for PositivityTheory.Pf1.LDual2.isLSeg_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:30:07.131085+00:00
-- url     : https://prove2.me/submissions/95c3058c-4404-40a8-9f11-8cb6078ff4a0

import Mathlib
import Definitions.hex_57.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductRepresentationReorderEquiv
import Definitions.hex_43.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiProdCompInvTranspose
import Definitions.hex_85.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCosocleComp
import Definitions.hex_61.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalInvTranspose
import Definitions.hex_40.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistInvTransposeDetChar
import Definitions.hex_4f.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContragredientEqInvTransposeClass
import Definitions.hex_b8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIrreducibleComp
import Definitions.hex_c2.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SegDualExistsTerms
import Definitions.hex_e0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrecedesOfSegDualPrecedes
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_b1.hex_df.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_MultiProdCompInvTranspose
import Theorems.hex_aa.hex_fb.Thm_PositivityTheory_Pf1_LDual2_multiProd_comp_invTranspose
import Theorems.hex_88.hex_fe.Thm_PositivityTheory_Pf1_LDual2_prodIrr_congr
import Theorems.hex_dd.hex_53.Thm_PositivityTheory_Pf1_LDual2_prodIrr_cast
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_3d.hex_58.Thm_GlobalTheory_CosocleComp_isCosocle_comp
import Theorems.hex_40.hex_6e.Thm_GlobalTheory_DualClassTranspose_dualCl_iff
import Theorems.hex_4b.hex_8c.Thm_GlobalTheory_GelfandKazhdan_invTranspose_invTranspose
import Theorems.hex_d2.hex_87.Thm_GlobalTheory_InvTransposeProd_multiProd_comp_invTranspose
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_LocGL_HasSupport_of_equiv
import Theorems.hex_95.hex_82.Thm_GlobalTheory_LocGL_InertEquiv_of_equiv
import Theorems.hex_70.hex_33.Thm_GlobalTheory_LocGL_IsCosocle_of_equiv
import Theorems.hex_89.hex_2f.Thm_GlobalTheory_LocGL_IsLSeg_of_equiv
import Theorems.hex_a1.hex_34.Thm_GlobalTheory_LocGL_IsL_of_equiv
import Theorems.hex_c2.hex_14.Thm_GlobalTheory_LocGL_IsSocle_of_equiv
import Theorems.hex_6f.hex_46.Thm_GlobalTheory_LocGL_IsZSeg_of_equiv
import Theorems.hex_84.hex_5d.Thm_GlobalTheory_LocGL_IsZ_of_equiv
import Theorems.hex_cd.hex_89.Thm_GlobalTheory_Parabolic_HasCuspSupport_of_equiv
import Theorems.hex_3e.hex_2e.Thm_GlobalTheory_SegDualProof_segDual_exists_terms
import Theorems.hex_8c.hex_67.Thm_GlobalTheory_SmGL_HasFiniteLength_of_equiv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_3e.hex_6d.Thm_GlobalTheory_TypeTame_invTranspose_invTranspose
import Theorems.hex_bf.hex_24.Thm_GlobalTheory_WeilDeligne_IsPurePair_of_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.JHMult GlobalTheory.TypeTame
noncomputable section
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.LDual2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Pf1.LDual2
theorem _root_.solution (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (D : IrrGL k → IrrGL k)
    (hD : ∀ x y, DualCl x y ↔ y = D x) (hDD : ∀ x, D (D x) = x)
    (hnu : ∀ (x : IrrGL k) (s : ℂ), D (x.nu s) = (D x).nu (-s)) (hcusp : ∀ x, x.IsCusp → (D x).IsCusp)
    (hdeg : ∀ x, (D x).1 = x.1) (Δ Δ' : Segment k) (x : IrrGL k) (hx : IsLSeg Δ x.rep) (hΔ : SegDual Δ Δ') :
    IsLSeg Δ' (D x).rep := by
  obtain ⟨hlen, hterm⟩ := (GlobalTheory.SegDualProof.segDual_exists_terms k D hD hDD hnu hcusp hdeg Δ).2 Δ' hΔ
  have key : ∀ w : IrrGL k, ∃ (h1 : IsSmooth (w.rep.comp (invTranspose w.1)))
      (h2 : Representation.IsIrreducible (w.rep.comp (invTranspose w.1))),
      D w = IrrGL.of (w.rep.comp (invTranspose w.1)) h1 h2 :=
    fun w => (GlobalTheory.DualClassTranspose.dualCl_iff k hA w (D w)).1 ((hD w _).2 rfl)
  choose s1 s2 hs using key
  obtain ⟨hd, hcos⟩ := hx
  have hd' : ∑ a, (Δ.term (Fin.rev a)).1 = x.1 := by
    rw [← hd]
    exact Equiv.sum_comp Fin.revPerm fun a => (Δ.term a).1
  have hsurj : Function.Surjective (invTranspose (R := k) x.1) :=
    fun g => ⟨_, invTranspose_invTranspose _ g⟩
  have c1 := GlobalTheory.CosocleComp.isCosocle_comp _ _ _ _ _ _ (invTranspose (R := k) x.1) hsurj hcos
  obtain ⟨e1⟩ := multiProd_comp_invTranspose k Δ.len x.1 (fun a => (Δ.term a).1)
    (stdBlocks (fun a => (Δ.term a).1) hd) (stdBlocks (fun a => (Δ.term (Fin.rev a)).1) hd') _
    (fun a => (Δ.term a).rep)
  have e2 := prodIrrEquiv hd' (fun a => (Δ.term (Fin.rev a)).rep.comp (invTranspose (Δ.term (Fin.rev a)).1))
    (fun a => s1 _) (fun a => s2 _)
  have hfam : (fun a : Fin Δ.len => IrrGL.of ((Δ.term (Fin.rev a)).rep.comp (invTranspose (Δ.term (Fin.rev a)).1))
      (s1 _) (s2 _)) = fun a => Δ'.term (Fin.cast hlen.symm a) := by
    funext a
    rw [← hs]
    show D (Δ.first.nu (((Fin.rev a : Fin Δ.len) : ℕ) : ℂ)) = Δ'.first.nu (((a : ℕ)) : ℂ)
    rw [hterm a a.2, Fin.val_rev, Nat.cast_sub (by omega : (a : ℕ) + 1 ≤ Δ.len)]
    push_cast
    ring_nf
  have hd2 : ∑ a, (Δ'.term (Fin.cast hlen.symm a)).1 = x.1 := by
    rw [← hd']
    exact Finset.sum_congr rfl fun a _ => (congrArg Sigma.fst (congrFun hfam a)).symm
  have hd0 : ∑ a, (Δ'.term a).1 = x.1 := by
    rw [← hd2]
    exact (Equiv.sum_comp (finCongr hlen.symm) fun a => (Δ'.term a).1).symm
  obtain ⟨E3⟩ := prodIrr_congr hfam hd' hd2
  obtain ⟨E4⟩ := prodIrr_cast hlen.symm Δ'.term hd2 hd0
  rw [hs x]
  exact ⟨hd0, c1.of_equiv (IrrGL.equivOf _ (s1 x) (s2 x)) (e1.trans (e2.trans (E3.trans E4)))⟩
end PositivityTheory.Pf1.LDual2
