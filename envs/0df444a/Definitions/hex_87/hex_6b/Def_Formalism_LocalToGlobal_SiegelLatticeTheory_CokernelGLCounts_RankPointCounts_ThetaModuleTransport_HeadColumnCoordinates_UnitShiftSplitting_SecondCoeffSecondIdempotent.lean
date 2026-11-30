-- Prove2me | Definitions.hex_87.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_SecondCoeffSecondIdempotent
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_SecondCoeffSecondIdempotent
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:10:15.513817+00:00
-- url     : https://prove2.me/theorems/876bbb9c-e2d2-5672-b9ef-256e27bfd19f
-- title:
--   Second Coeff Second Idempotent
-- statement:
--   Definitions and structural lemmas for Second Coeff Second Idempotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitShiftSplitting/SecondCoeffSecondIdempotent.lean

import Definitions.hex_68.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_FormSplitP
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_1c.hex_b1.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_firstComponent_smul
import Theorems.hex_c1.hex_ad.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_secondComponent_smul
import Theorems.hex_3e.hex_b6.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_mem_O_of_comp
import Theorems.hex_bd.hex_d9.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUG_e_alg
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
section Block
variable {A B C D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
variable (Θ : A × B ≃+ C × D)
def blk1 (h1 : ∀ x, (Θ (x, 0)).2 = 0) (h1' : ∀ z, (Θ.symm (z, 0)).2 = 0) : A ≃+ C where
  toFun x := (Θ (x, 0)).1
  invFun z := (Θ.symm (z, 0)).1
  left_inv x := by
    have e1 : Θ (x, 0) = ((Θ (x, 0)).1, 0) := Prod.ext rfl (h1 x)
    have := Θ.symm_apply_apply (x, 0)
    rw [e1] at this
    simp only [this]
  right_inv z := by
    have e1 : Θ.symm (z, 0) = ((Θ.symm (z, 0)).1, 0) := Prod.ext rfl (h1' z)
    have := Θ.apply_symm_apply (z, 0)
    rw [e1] at this
    simp only [this]
  map_add' x y := by
    rw [show ((x + y, 0) : A × B) = (x, 0) + (y, 0) by simp, map_add]
    rfl
def blk2 (h2 : ∀ y, (Θ (0, y)).1 = 0) (h2' : ∀ z, (Θ.symm (0, z)).1 = 0) : B ≃+ D where
  toFun y := (Θ (0, y)).2
  invFun z := (Θ.symm (0, z)).2
  left_inv y := by
    have e1 : Θ (0, y) = (0, (Θ (0, y)).2) := Prod.ext (h2 y) rfl
    have := Θ.symm_apply_apply (0, y)
    rw [e1] at this
    simp only [this]
  right_inv z := by
    have e1 : Θ.symm (0, z) = (0, (Θ.symm (0, z)).2) := Prod.ext (h2' z) rfl
    have := Θ.apply_symm_apply (0, z)
    rw [e1] at this
    simp only [this]
  map_add' x y := by
    rw [show ((0, x + y) : A × B) = (0, x) + (0, y) by simp, map_add]
    rfl
end Block
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L} {r : ℕ}
def eps1 (g : SplitG M.L) : M.L.O := ⟨g.e.symm (1, 0), mem_O_of_comp g _ (by simp) (by simp)⟩
def eps2 (g : SplitG M.L) : M.L.O := ⟨g.e.symm (0, 1), mem_O_of_comp g _ (by simp) (by simp)⟩
def dgO (g : SplitG M.L) (c : 𝒪[F]) : M.L.O :=
  ⟨algebraMap F E c, mem_O_of_comp g _ (by rw [Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG.e_alg]; exact c.2)
    (by rw [Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG.e_alg]; exact c.2)⟩
theorem firstCoeff_firstIdempotent : c1 g (eps1 g) = 1 := Subtype.ext (by simp [c1, eps1])
theorem secondCoeff_firstIdempotent : c2 g (eps1 g) = 0 := Subtype.ext (by simp [c2, eps1])
theorem firstCoeff_secondIdempotent : c1 g (eps2 g) = 0 := Subtype.ext (by simp [c1, eps2])
theorem secondCoeff_secondIdempotent : c2 g (eps2 g) = 1 := Subtype.ext (by simp [c2, eps2])
variable (hs : M.split = some g)
variable {T T' : F} {TT : M.R} {Zh Zh₁ Zh₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
  {Z Zσ Z₁ Z₂ Zσ₁ Zσ₂ : M.Mat (r + 1)}
theorem splitH_mk (h : GHyp M g T T' TT Zh Z Zσ) (Y : Ix r → M.L.O) :
    splitH hs h (Submodule.Quotient.mk Y : DG g Zh T T') =
      ((QuotientAddGroup.mk (cmp1 hs Y) : DD1 hs Z TT), (QuotientAddGroup.mk (cmp2 hs Y) : DD1 hs Zσ TT)) := rfl
theorem firstIdempotent_split (h : GHyp M g T T' TT Zh Z Zσ) (v : DG g Zh T T') :
    splitH hs h (eps1 g • v) = ((splitH hs h v).1, 0) := by
  obtain ⟨Y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [← Submodule.Quotient.mk_smul, splitH_mk, splitH_mk, firstComponent_smul, secondComponent_smul, firstCoeff_firstIdempotent, secondCoeff_firstIdempotent, map_one,
    map_zero, one_smul, zero_smul]
  rfl
theorem secondIdempotent_split (h : GHyp M g T T' TT Zh Z Zσ) (v : DG g Zh T T') :
    splitH hs h (eps2 g • v) = (0, (splitH hs h v).2) := by
  obtain ⟨Y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [← Submodule.Quotient.mk_smul, splitH_mk, splitH_mk, firstComponent_smul, secondComponent_smul, firstCoeff_secondIdempotent, secondCoeff_secondIdempotent, map_one,
    map_zero, one_smul, zero_smul]
  rfl
variable (h₁ : GHyp M g T T' TT Zh₁ Z₁ Zσ₁) (h₂ : GHyp M g T T' TT Zh₂ Z₂ Zσ₂)
def bigT (θ : DG g Zh₁ T T' ≃ₗ[M.L.O] DG g Zh₂ T T') :
    DD1 hs Z₁ TT × DD1 hs Zσ₁ TT ≃+ DD1 hs Z₂ TT × DD1 hs Zσ₂ TT :=
  (splitH hs h₁).symm.trans (θ.toAddEquiv.trans (splitH hs h₂))
theorem lin_split1 {Zh Zh' : Matrix (Fin (r + 1)) (Fin (r + 1)) E} {Z Zσ Z' Zσ' : M.Mat (r + 1)}
    (h : GHyp M g T T' TT Zh Z Zσ) (h' : GHyp M g T T' TT Zh' Z' Zσ')
    (θ : DG g Zh T T' ≃ₗ[M.L.O] DG g Zh' T T') (x : DD1 hs Z TT) :
    (splitH hs h' (θ ((splitH hs h).symm (x, 0)))).2 = 0 := by
  set u := (splitH hs h).symm (x, 0) with hu_def
  have hu : eps1 g • u = u := by
    apply (splitH hs h).injective
    rw [firstIdempotent_split, hu_def, AddEquiv.apply_symm_apply]
  have hθ : θ u = eps1 g • θ u := by rw [← map_smul, hu]
  rw [hθ, firstIdempotent_split]
theorem lin_split2 {Zh Zh' : Matrix (Fin (r + 1)) (Fin (r + 1)) E} {Z Zσ Z' Zσ' : M.Mat (r + 1)}
    (h : GHyp M g T T' TT Zh Z Zσ) (h' : GHyp M g T T' TT Zh' Z' Zσ')
    (θ : DG g Zh T T' ≃ₗ[M.L.O] DG g Zh' T T') (y : DD1 hs Zσ TT) :
    (splitH hs h' (θ ((splitH hs h).symm (0, y)))).1 = 0 := by
  set u := (splitH hs h).symm (0, y) with hu_def
  have hu : eps2 g • u = u := by
    apply (splitH hs h).injective
    rw [secondIdempotent_split, hu_def, AddEquiv.apply_symm_apply]
  have hθ : θ u = eps2 g • θ u := by rw [← map_smul, hu]
  rw [hθ, secondIdempotent_split]
def th1 (θ : DG g Zh₁ T T' ≃ₗ[M.L.O] DG g Zh₂ T T') : DD1 hs Z₁ TT ≃+ DD1 hs Z₂ TT :=
  blk1 (bigT hs h₁ h₂ θ) (fun x => lin_split1 hs h₁ h₂ θ x) (fun z => lin_split1 hs h₂ h₁ θ.symm z)
def th2 (θ : DG g Zh₁ T T' ≃ₗ[M.L.O] DG g Zh₂ T T') : DD1 hs Zσ₁ TT ≃+ DD1 hs Zσ₂ TT :=
  blk2 (bigT hs h₁ h₂ θ) (fun y => lin_split2 hs h₁ h₂ θ y) (fun z => lin_split2 hs h₂ h₁ θ.symm z)
end Formalism.L2.SG.LocalCountModules.AlgGSplit


