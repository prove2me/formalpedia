-- Prove2me | Definitions.hex_dc.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_FirstQuotientOfQuotientEq
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_FirstQuotientOfQuotientEq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:57:36.573731+00:00
-- url     : https://prove2.me/theorems/dcd9c7ca-f6bd-5745-a778-944b093d3428
-- title:
--   First Quotient Of Quotient Eq
-- statement:
--   Definitions and structural lemmas for First Quotient Of Quotient Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/DeterminantUnitTheta/FirstQuotientOfQuotientEq.lean

import Definitions.hex_d2.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_LaGLinApply
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4c.hex_da.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_firstQuotient_eq_zero_iff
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L} {r : ℕ}
section Basic
variable (hs : M.split = some g) (Z : M.Mat (r + 1)) (TT : M.R)
theorem quotientMk_eq_iff_sub_mem_LL (x y : Fin (r + 1) → M.R) : mk1 hs Z TT x = mk1 hs Z TT y ↔ x - y ∈ LL hs Z TT := by
  exact QuotientAddGroup.eq_iff_sub_mem
theorem firstQuotient_of_quotient_eq {x y : Fin (r + 1) → M.R}
    (h : (Submodule.Quotient.mk x : MbMod Z.Z) = Submodule.Quotient.mk y) : mk1 hs Z TT x = mk1 hs Z TT y := by
  rw [quotientMk_eq_iff_sub_mem_LL]
  rw [Submodule.Quotient.eq] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun M.R).mp h
  rw [LL, AddMonoidHom.mem_range]
  refine ⟨Fin.snoc (α := fun _ => M.R) c 0, ?_⟩
  simp only [llMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.snoc_last, map_zero, mul_zero, zero_smul, sub_zero]
  rw [← hc]
  funext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, mul_comm]
theorem mk_llMap (w : Fin (r + 1) → M.R) :
    (Submodule.Quotient.mk (llMap hs Z TT w) : MbMod Z.Z) =
      w (Fin.last r) • bCls Z.Z - (TT * dgR hs (trO hs (w (Fin.last r)))) • eCl Z.Z := by
  simp only [llMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
  congr 1
  unfold bCls
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  have hsum : Z.Z.mulVec w - w (Fin.last r) • (fun i => Z.Z i (Fin.last r)) =
      ∑ a : Fin r, w a.castSucc • (fun i => Z.Z i a.castSucc) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [Fin.sum_univ_castSucc]
    simp only [mul_comm]
    ring
  rw [hsum]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
end Basic
section ThetaOf
variable (hs : M.split = some g) {Z₁ Z₂ : M.Mat (r + 1)} (TT : M.R)
def liftG (γ : MbMod Z₁.Z →ₗ[M.R] MbMod Z₂.Z) (v : Fin (r + 1) → M.R) : Fin (r + 1) → M.R :=
  Classical.choose (Submodule.Quotient.mk_surjective _ (γ (Submodule.Quotient.mk v)))
theorem liftG_spec (γ : MbMod Z₁.Z →ₗ[M.R] MbMod Z₂.Z) (v : Fin (r + 1) → M.R) :
    (Submodule.Quotient.mk (liftG γ v) : MbMod Z₂.Z) = γ (Submodule.Quotient.mk v) := Classical.choose_spec (Submodule.Quotient.mk_surjective _ (γ (Submodule.Quotient.mk v)))
def thF (γ : MbMod Z₁.Z →ₗ[M.R] MbMod Z₂.Z) : (Fin (r + 1) → M.R) →+ DD1 hs Z₂ TT where
  toFun v := mk1 hs Z₂ TT (liftG γ v)
  map_zero' := by
    rw [show (0 : DD1 hs Z₂ TT) = mk1 hs Z₂ TT 0 from rfl]
    apply firstQuotient_of_quotient_eq
    rw [liftG_spec, Submodule.Quotient.mk_zero, map_zero, Submodule.Quotient.mk_zero]
  map_add' v w := by
    rw [show mk1 hs Z₂ TT (liftG γ v) + mk1 hs Z₂ TT (liftG γ w) = mk1 hs Z₂ TT (liftG γ v + liftG γ w)
      from rfl]
    apply firstQuotient_of_quotient_eq
    rw [liftG_spec, Submodule.Quotient.mk_add, Submodule.Quotient.mk_add, liftG_spec, liftG_spec, map_add]
theorem thF_ker (γ : MbMod Z₁.Z →ₗ[M.R] MbMod Z₂.Z) (hb : γ (bCls Z₁.Z) = bCls Z₂.Z)
    (he : γ (eCl Z₁.Z) = eCl Z₂.Z) : LL hs Z₁ TT ≤ (thF hs TT γ).ker := by
  intro l hl
  obtain ⟨m, rfl⟩ := hl
  rw [AddMonoidHom.mem_ker]
  show mk1 hs Z₂ TT (liftG γ (llMap hs Z₁ TT m)) = 0
  rw [firstQuotient_of_quotient_eq hs Z₂ TT (y := llMap hs Z₂ TT m) ?_, (firstQuotient_eq_zero_iff hs Z₂ TT _).mpr ⟨m, rfl⟩]
  rw [liftG_spec, mk_llMap, mk_llMap, map_sub, map_smul, map_smul, hb, he]
def thOf (γ : MbMod Z₁.Z →ₗ[M.R] MbMod Z₂.Z) (hb : γ (bCls Z₁.Z) = bCls Z₂.Z)
    (he : γ (eCl Z₁.Z) = eCl Z₂.Z) : DD1 hs Z₁ TT →+ DD1 hs Z₂ TT :=
  QuotientAddGroup.lift (LL hs Z₁ TT) (thF hs TT γ) (thF_ker hs TT γ hb he)
theorem thOf_spec (γ : MbMod Z₁.Z →ₗ[M.R] MbMod Z₂.Z) (hb : γ (bCls Z₁.Z) = bCls Z₂.Z)
    (he : γ (eCl Z₁.Z) = eCl Z₂.Z) {v w : Fin (r + 1) → M.R}
    (h : γ (Submodule.Quotient.mk v) = Submodule.Quotient.mk w) :
    thOf hs TT γ hb he (mk1 hs Z₁ TT v) = mk1 hs Z₂ TT w := by
  show thF hs TT γ v = mk1 hs Z₂ TT w
  apply firstQuotient_of_quotient_eq
  rw [liftG_spec, h]
def thEquiv (γ : IsoMbe Z₁.Z Z₂.Z) : DD1 hs Z₁ TT ≃+ DD1 hs Z₂ TT :=
  have hb' : γ.1.symm (bCls Z₂.Z) = bCls Z₁.Z := (LinearEquiv.symm_apply_eq _).2 γ.2.1.symm
  have he' : γ.1.symm (eCl Z₂.Z) = eCl Z₁.Z := (LinearEquiv.symm_apply_eq _).2 γ.2.2.symm
  { toFun := thOf hs TT γ.1.toLinearMap γ.2.1 γ.2.2
    invFun := thOf hs TT γ.1.symm.toLinearMap hb' he'
    left_inv := fun x => by
      induction x using QuotientAddGroup.induction_on with
      | H v =>
        obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (γ.1 (Submodule.Quotient.mk v))
        show thOf hs TT γ.1.symm.toLinearMap hb' he' (thOf hs TT γ.1.toLinearMap γ.2.1 γ.2.2 (mk1 hs Z₁ TT v)) =
          mk1 hs Z₁ TT v
        rw [thOf_spec hs TT _ _ _ hw.symm, thOf_spec hs TT _ _ _]
        show γ.1.symm _ = _
        rw [hw, LinearEquiv.symm_apply_apply]
    right_inv := fun x => by
      induction x using QuotientAddGroup.induction_on with
      | H v =>
        obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (γ.1.symm (Submodule.Quotient.mk v))
        show thOf hs TT γ.1.toLinearMap γ.2.1 γ.2.2 (thOf hs TT γ.1.symm.toLinearMap hb' he' (mk1 hs Z₂ TT v)) =
          mk1 hs Z₂ TT v
        rw [thOf_spec hs TT _ _ _ hw.symm, thOf_spec hs TT _ _ _]
        show γ.1 _ = _
        rw [hw, LinearEquiv.apply_symm_apply]
    map_add' := map_add _ }
end ThetaOf
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork


