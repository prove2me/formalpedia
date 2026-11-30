-- Prove2me | Definitions.hex_54.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_EmbeddingSecondComponent
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_EmbeddingSecondComponent
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T22:35:22.350763+00:00
-- url     : https://prove2.me/theorems/548ef42a-e38e-5753-8a7c-4315d3754d44
-- title:
--   Embedding Second Component
-- statement:
--   Definitions and structural lemmas for Embedding Second Component, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitShiftSplitting/EmbeddingSecondComponent.lean

import Definitions.hex_d0.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_GSteps
import Definitions.hex_8d.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_ExistsUnitShift
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_01.hex_ae.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUG_comp_mem_O
import Theorems.hex_3e.hex_79.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUG_mem_R_of
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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


set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
namespace Formalism.L2.SG.LocalCountModules.AlgGSplit
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L}
theorem fst_mem (g : SplitG M.L) (x : M.L.O) : (g.e (x : E)).1 ∈ 𝒪[F] := (Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG.comp_mem_O g x.2).1
theorem snd_mem (g : SplitG M.L) (x : M.L.O) : (g.e (x : E)).2 ∈ 𝒪[F] := (Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG.comp_mem_O g x.2).2
def c1 (g : SplitG M.L) (x : M.L.O) : 𝒪[F] := ⟨_, fst_mem g x⟩
def c2 (g : SplitG M.L) (x : M.L.O) : 𝒪[F] := ⟨_, snd_mem g x⟩
def rOf (hs : M.split = some g) (a b : 𝒪[F]) : M.R :=
  ⟨g.e.symm ((a : F), (a : F) + (g.q : F) * b),
    mem_R_of hs _ a (a + g.q * b) (-b) (by simp) (by push_cast; ring)⟩
theorem e_rOf (hs : M.split = some g) (a b : 𝒪[F]) :
    g.e ((rOf hs a b : M.R) : E) = ((a : F), (a : F) + (g.q : F) * b) := by
  simp [rOf]
variable (hs : M.split = some g) {r : ℕ}
def cmp1 : (Ix r → M.L.O) →+ (Fin (r + 1) → M.R) where
  toFun Y a := rOf hs (c1 g (Y (Sum.inl a))) (c1 g (Y (Sum.inr a)))
  map_zero' := by
    funext a; apply Subtype.ext; apply g.e.injective
    rw [e_rOf]; simp [c1]
  map_add' Y W := by
    funext a; apply Subtype.ext; apply g.e.injective
    simp only [Pi.add_apply, Subring.coe_add, map_add, e_rOf, c1, Prod.fst_add]
    refine Prod.ext ?_ ?_ <;> simp; ring
def cmp2 : (Ix r → M.L.O) →+ (Fin (r + 1) → M.R) where
  toFun Y a := rOf hs (c2 g (Y (Sum.inl a))) (c2 g (Y (Sum.inr a)))
  map_zero' := by
    funext a; apply Subtype.ext; apply g.e.injective
    rw [e_rOf]; simp [c2]
  map_add' Y W := by
    funext a; apply Subtype.ext; apply g.e.injective
    simp only [Pi.add_apply, Subring.coe_add, map_add, e_rOf, c2, Prod.snd_add]
    refine Prod.ext ?_ ?_ <;> simp; ring
theorem embedding_firstComponent (Y : Ix r → M.L.O) (a : Fin (r + 1)) :
    g.e ((cmp1 hs Y a : M.R) : E) = ((g.e (Y (Sum.inl a) : E)).1,
      (g.e (Y (Sum.inl a) : E)).1 + (g.q : F) * (g.e (Y (Sum.inr a) : E)).1) := by
  show g.e ((rOf hs _ _ : M.R) : E) = _
  rw [e_rOf]
  rfl
theorem embedding_secondComponent (Y : Ix r → M.L.O) (a : Fin (r + 1)) :
    g.e ((cmp2 hs Y a : M.R) : E) = ((g.e (Y (Sum.inl a) : E)).2,
      (g.e (Y (Sum.inl a) : E)).2 + (g.q : F) * (g.e (Y (Sum.inr a) : E)).2) := by
  show g.e ((rOf hs _ _ : M.R) : E) = _
  rw [e_rOf]
  rfl
theorem e_iota1_inl (l : Fin (r + 1) → M.R) (a : Fin (r + 1)) :
    g.e ((iota1 hs l (Sum.inl a) : M.L.O) : E) = ((g.e (l a : E)).1, 0) := by
  simp [iota1]
theorem e_iota1_inr (l : Fin (r + 1) → M.R) (a : Fin (r + 1)) :
    g.e ((iota1 hs l (Sum.inr a) : M.L.O) : E) = (((g.e (l a : E)).2 - (g.e (l a : E)).1) / (g.q : F), 0) := by
  simp [iota1]
theorem e_iota2 (l : Fin (r + 1) → M.R) (i : Ix r) :
    g.e ((iota2 hs l i : M.L.O) : E) = (0, (g.e (iota1 hs l i : E)).1) := by
  show g.e (M.L.cj (iota1 hs l i : E)) = _
  rw [g.e_cj]
  rcases i with a | a
  · rw [e_iota1_inl]
    rfl
  · rw [e_iota1_inr]
    rfl
theorem firstComponent_iotaOne (l : Fin (r + 1) → M.R) : cmp1 hs (iota1 hs l) = l := by
  have hq : (g.q : F) ≠ 0 := fun h => g.q_irr.ne_zero (Subtype.ext (by simpa using h))
  funext a
  apply Subtype.ext
  apply g.e.injective
  rw [embedding_firstComponent, e_iota1_inl, e_iota1_inr]
  ext
  · rfl
  · simp only
    field_simp
    ring
theorem secondComponent_iotaOne (l : Fin (r + 1) → M.R) : cmp2 hs (iota1 hs l) = 0 := by
  funext a
  apply Subtype.ext
  apply g.e.injective
  rw [embedding_secondComponent, e_iota1_inl, e_iota1_inr]
  simp
theorem firstComponent_iotaTwo (l : Fin (r + 1) → M.R) : cmp1 hs (iota2 hs l) = 0 := by
  funext a
  apply Subtype.ext
  apply g.e.injective
  rw [embedding_firstComponent, e_iota2, e_iota2]
  simp
theorem secondComponent_iotaTwo (l : Fin (r + 1) → M.R) : cmp2 hs (iota2 hs l) = l := by
  have hq : (g.q : F) ≠ 0 := fun h => g.q_irr.ne_zero (Subtype.ext (by simpa using h))
  funext a
  apply Subtype.ext
  apply g.e.injective
  rw [embedding_secondComponent, e_iota2, e_iota2, e_iota1_inl, e_iota1_inr]
  ext
  · rfl
  · simp only
    field_simp
    ring
theorem iota_cmp (Y : Ix r → M.L.O) : iota1 hs (cmp1 hs Y) + iota2 hs (cmp2 hs Y) = Y := by
  have hq : (g.q : F) ≠ 0 := fun h => g.q_irr.ne_zero (Subtype.ext (by simpa using h))
  funext i
  apply Subtype.ext
  apply g.e.injective
  rw [Pi.add_apply, Subring.coe_add, map_add, e_iota2]
  rcases i with a | a
  · rw [e_iota1_inl, e_iota1_inl, embedding_firstComponent, embedding_secondComponent]
    ext <;> simp
  · rw [e_iota1_inr, e_iota1_inr, embedding_firstComponent, embedding_secondComponent]
    ext <;> simp <;> field_simp
def splitE : (Ix r → M.L.O) ≃+ (Fin (r + 1) → M.R) × (Fin (r + 1) → M.R) where
  toFun Y := (cmp1 hs Y, cmp2 hs Y)
  invFun p := iota1 hs p.1 + iota2 hs p.2
  left_inv Y := iota_cmp hs Y
  right_inv p := by
    simp only [map_add, firstComponent_iotaOne, secondComponent_iotaOne, firstComponent_iotaTwo, secondComponent_iotaTwo, add_zero, zero_add]
  map_add' Y W := by simp only [map_add, Prod.mk_add_mk]
end Formalism.L2.SG.LocalCountModules.AlgGSplit


