-- Prove2me | Definitions.hex_1b.hex_38.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SingleMemIdAt
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_SingleMemIdAt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T20:57:51.122391+00:00
-- url     : https://prove2.me/theorems/1b38ba85-9969-5f9e-b2ce-aef520982d8e
-- title:
--   Single Mem Id At
-- statement:
--   Definitions and structural lemmas for Single Mem Id At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/SingleMemIdAt.lean

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_35.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsInertPlOfInertOff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_29.hex_28.Thm_GlobalTheory_AdelicU_Supp_compFin_singleTens_self
import Theorems.hex_6d.hex_9c.Thm_GlobalTheory_AdelicU_Supp_isPlaceIdem_placeIdem
import Theorems.hex_96.hex_5d.Thm_GlobalTheory_AdelicU_Supp_isSplitIdem_iff_exists
import Theorems.hex_b8.hex_f9.Thm_GlobalTheory_AdelicU_Supp_splitAt_splitIdemAd
import Theorems.hex_1c.hex_52.Thm_GlobalTheory_AdelicU_Supp_splitIdemAd_mul
import Theorems.hex_98.hex_ef.Thm_GlobalTheory_AdelicU_Supp_suppAt_splitIdemAd
import Theorems.hex_2d.hex_d9.Thm_GlobalTheory_AdelicU_continuous_splitProj
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_1e.hex_5c.Thm_GlobalTheory_AdelicU_splitEquiv_val
import Theorems.hex_fa.hex_e0.Thm_GlobalTheory_AutFunCompare_continuous_tensNU
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_6c.hex_1d.Thm_GlobalTheory_DoubleCosetComm_InDC_mul
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_7e.hex_4c.Thm_GlobalTheory_IdemPrime_mem_iff
import Theorems.hex_30.hex_4c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeckeIntertwinersInert_HeckeRows_split
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_20.hex_81.Thm_GlobalTheory_LatVac_gram_det_isUnit
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_0a.hex_b7.Thm_GlobalTheory_Per_IsFact_smul
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_08.hex_6a.Thm_GlobalTheory_QNorm_NormOpen_continuous_eval
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_39.hex_45.Thm_GlobalTheory_StepLaw_ResAt_mul
import Theorems.hex_50.hex_7d.Thm_GlobalTheory_StepLaw_UnrOff_mul
import Theorems.hex_ec.hex_22.Thm_GlobalTheory_UnitarySplit_mem_iff
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AdelicU.Supp.compFin_singleTens_self


set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FinPl.Model
open GlobalTheory.AdelicU GlobalTheory.AdelicU.Supp
variable {D : D7}
local instance relAt (v : Pl D) : ValuativeRel (Fv D.host.F v) := GlobalTheory.LocalData.complRel v
local instance locAt (v : Pl D) : IsNonarchimedeanLocalField (Fv D.host.F v) := GlobalTheory.LocalData.isLocalField v
def secAt {v : Pl D} (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v) : Fv D.host.F v →+ AE D :=
  AddMonoidHom.mk' (fun a => singleTens D.host.E v (a ⊗ₜ[D.host.F] (1 : D.host.E)) * splitIdemAd (isCMExt_host D) τ)
    fun a b => by rw [TensorProduct.add_tmul, map_add, add_mul]
def prAt {v : Pl D} (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v) : AE D →+* Fv D.host.F v :=
  (splitProj τ).toRingHom.comp (GlobalTheory.AdelicU.compFin D.host.F D.host.E v)
theorem mem_int_iff {v : Pl D} (a : Fv D.host.F v) : a ∈ 𝒪[Fv D.host.F v] ↔ Valued.v a ≤ 1 := by
  have : (Valued.v : Valuation (Fv D.host.F v) (WithZero (Multiplicative ℤ))).Compatible :=
    Valuation.Compatible.ofValuation _
  rw [Valuation.mem_integer_iff,
    (isEquiv (valuation (Fv D.host.F v)) (Valued.v : Valuation (Fv D.host.F v) (WithZero (Multiplicative ℤ)))).le_one_iff_le_one]
def splitPt {v : Pl D} (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v) : SplitPt D (Fv D.host.F v) where
  v := v
  e := splitIdemAd (isCMExt_host D) τ
  split := isSplitIdem_iff_exists.2 ⟨v, τ, rfl⟩
  above := ⟨_, isPlaceIdem_placeIdem D v, (splitAt_splitIdemAd τ).2.2⟩
  pr := prAt τ
  sec := secAt τ
  pr_sec a := by
    change splitProj τ (GlobalTheory.AdelicU.compFin _ _ v (singleTens _ v _ * singleTens _ v _)) = a
    rw [map_mul, compFin_singleTens_self, compFin_singleTens_self, map_mul, splitProj_tmul, splitProj_splitIdem, map_one,
      mul_one, mul_one]
  sec_pr x := (splitIdemAd_mul (isCMExt_host D) τ x).symm
  cont_pr := (continuous_splitProj τ).comp
    (GlobalTheory.AutFunCompare.continuous_tensNU (E := D.host.E) (evFin D.host.F v).toLinearMap (map_mul (evFin D.host.F v)) (by
      exact (RestrictedProduct.continuous_eval v).comp continuous_snd))
  cont_sec := by
    have h1 : Continuous fun a : AF D.host.F => (a ⊗ₜ[D.host.F] (1 : D.host.E) : AE D) :=
      (continuous_id.smul (continuous_const (y := (1 : AE D)))).congr fun a => by
        change a • ((1 : AF D.host.F) ⊗ₜ[D.host.F] (1 : D.host.E)) = _
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact (h1.comp (Continuous.prodMk continuous_const (continuous_singleFin v))).mul continuous_const
  int_iff a := (mem_int_iff a).trans (GlobalTheory.IdemPrime.mem_iff (splitAt_splitIdemAd τ) a).symm
theorem isHermND (V : HSp D) : IsHermND D.sp.cm.sig V.gram :=
  ⟨fun i j => V.herm.eq (V.frame j) (V.frame i), (GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.gram_det_isUnit V).ne_zero⟩
def frame {v : Pl D} (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v) (S : HSp D) (β : GL (Fin S.rank) (Fv D.host.F v)) :
    Frame (splitPt τ) S (Fin S.rank) where
  b := β.val
  b' := (β⁻¹).val
  bb' := β.mul_inv
  b'b := β.inv_mul
  gl := (emb D.sp.cm.sig S.gram v).comp
    (((splitEquiv (isCMExt_host D) (isHermND S) τ).symm : GL (Fin S.rank) (Fv D.host.F v) →* _).comp
      (MulAut.conj β).toMonoidHom)
  gl_supp g := (suppAt_splitIdemAd S τ _).2 ⟨_, rfl⟩
  gl_mat g := by
    have h := splitEquiv_val (isCMExt_host D) (isHermND S) τ
      (proj D.sp.cm.sig S.gram v (emb D.sp.cm.sig S.gram v ((splitEquiv (isCMExt_host D) (isHermND S) τ).symm (β * g * β⁻¹))))
    conv at h => lhs; rw [proj_emb_self, ContinuousMulEquiv.apply_symm_apply]
    exact h.symm
def intGrp (D : D7) (v : Pl D) : AddSubgroup (AE D) :=
  (idAt D (· = v)).toAddSubgroup ⊓ (intAE D).comap (finPart D).toAddMonoidHom
end GlobalTheory.FinPl.Model
end


