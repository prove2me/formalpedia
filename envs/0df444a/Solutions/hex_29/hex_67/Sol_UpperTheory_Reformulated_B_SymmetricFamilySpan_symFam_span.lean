-- Prove2me | solution 1 for UpperTheory.Reformulated.B.SymmetricFamilySpan.symFam_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:36:51.934934+00:00
-- url     : https://prove2.me/submissions/0fcb8336-2e03-4d4b-90ae-c006e6e00667

import Mathlib
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_5d.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestBlockForm
import Definitions.hex_b4.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ObjSeg
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_0a.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FinalTheorems
import Definitions.hex_a8.hex_10.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SymmetricFamilySpan
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
private theorem UpperTheory.Reformulated.B.SymmetricFamilySpan.prod_span_mem {R A ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [Fintype ι] {V : ι → Type*} [∀ j, AddCommMonoid (V j)] [∀ j, Module R (V j)] (L : ∀ j, V j →ₗ[R] A)
    (G : ∀ j, Set (V j)) (M : Submodule R A) (h : ∀ s : ∀ j, V j, (∀ j, s j ∈ G j) → ∏ j, L j (s j) ∈ M)
    (s : ∀ j, V j) (hs : ∀ j, s j ∈ Submodule.span R (G j)) : ∏ j, L j (s j) ∈ M := by
  have h1 : ∏ j, L j (s j) ∈ ∏ j, Submodule.span R (L j '' G j) :=
    Finset.prod_hom_rel (r := fun (a : A) (N : Submodule R A) => a ∈ N) (Submodule.one_le.1 le_rfl)
      (fun j a N ha => Submodule.mul_mem_mul (Submodule.apply_mem_span_image_of_mem_span _ (hs j)) ha)
  rw [Submodule.prod_span] at h1
  refine Submodule.span_le.2 (fun x hx => ?_) h1
  obtain ⟨f, hf, rfl⟩ := (Set.mem_fintype_prod _ _).1 hx
  choose t ht e using hf
  simpa only [e, SetLike.mem_coe] using h t ht
end

set_option autoImplicit false

namespace UpperTheory.Reformulated.B.SymmetricFamilySpan
theorem _root_.solution :
    ∀ {O : Type} [inst : CommRing O] [inst_1 : IsDomain O] {C0 CE1 CE2 : ℝ}
    {X : Formalism.MainNotions.ColumnSystems.Loc} (β : Formalism.MainNotions.ColumnSystems.Pf.GlobalTheory X)
    (G :
      (j : Fin (Formalism.MainNotions.G.numSeg X.TT)) →
        Set
          (MvPolynomial (Formalism.MainNotions.G.BVar ((2 : ℕ) * Formalism.MainNotions.G.segS X.TT j + (1 : ℕ)) X.m (X.seg C0 CE1 CE2 j).t)
            (Formalism.MainNotions.G.KK O)))
    (M : Submodule O (MvPolynomial ((↥X.TT × Bool) × Fin (X.m + (1 : ℕ))) (Formalism.MainNotions.G.KK O))),
    (∀ (s : Formalism.MainNotions.ColumnSystems.Pf.Syms O C0 CE1 CE2 X),
        (∀ (j : Fin (Formalism.MainNotions.G.numSeg X.TT)), s j ∈ G j) → Formalism.MainNotions.ColumnSystems.Pf.symFam (Formalism.MainNotions.G.KK O) X.p C0 CE1 CE2 X β s ∈ M) →
      ∀ (s : Formalism.MainNotions.ColumnSystems.Pf.Syms O C0 CE1 CE2 X),
        (∀ (j : Fin (Formalism.MainNotions.G.numSeg X.TT)), s j ∈ Submodule.span O (G j)) →
          Formalism.MainNotions.ColumnSystems.Pf.symFam (Formalism.MainNotions.G.KK O) X.p C0 CE1 CE2 X β s ∈
            M := by
  intro O _ _ C0 CE1 CE2 X β G M h s hs
  open Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.G in exact UpperTheory.Reformulated.B.SymmetricFamilySpan.prod_span_mem (fun j =>
                                            (LinearMap.mulLeft O (digitMon (KK O) C0 CE1 CE2 X j (β j) * sTopMon (KK O) X.p C0 CE1 CE2 X j (β j))).comp
                                            ((MvPolynomial.aeval (R := KK O) (fun v => MvPolynomial.X (symVar C0 CE1 CE2 X j v) ^
                                              symLev X.p C0 CE1 CE2 X j v)).toLinearMap.restrictScalars O)) G M h s hs
end UpperTheory.Reformulated.B.SymmetricFamilySpan
