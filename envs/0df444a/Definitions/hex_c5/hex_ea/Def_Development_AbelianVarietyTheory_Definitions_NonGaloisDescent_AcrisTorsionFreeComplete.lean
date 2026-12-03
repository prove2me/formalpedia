-- Prove2me | Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T08:16:45.840723+00:00
-- url     : https://prove2.me/theorems/c5ea56c8-337d-508e-95e4-e4ed7351b3df
-- title:
--   Acris Torsion Free Complete
-- statement:
--   Definitions and structural lemmas for Acris Torsion Free Complete, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/AcrisTorsionFreeComplete.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_46.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompatibleRootsOfUnityAndTiltPadic
import Definitions.hex_3c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPrimitiveTiltedRootOfUnityLocalPeriodRingsData
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
import Definitions.hex_a3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRingsGaloisActionLawsFrobeniusComm
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_d4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTeichmullerTiltMinusOnePowDivEnvelope
import Definitions.hex_98.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffGaloisTilt
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_39.hex_31.Thm_DeRhamFiltrationZero_Bridge_alg_mem_FilD_zero
import Theorems.hex_6d.hex_3f.Thm_GlobalTheory_CrisLoc_unit_of_root
import Theorems.hex_38.hex_34.Thm_GlobalTheory_MemLoc_Model_core_isEps
import Theorems.hex_79.hex_ab.Thm_GlobalTheory_MemLoc_core_isEps
import Theorems.hex_81.hex_92.Thm_GlobalTheory_MemLoc_exists_mu_pow_div
import Theorems.hex_42.hex_37.Thm_GlobalTheory_MemLoc_exists_zeta_eps
import Theorems.hex_55.hex_b9.Thm_GlobalTheory_MemLoc_theta_eq_zero_iff_xi_dvd
import Theorems.hex_b4.hex_b5.Thm_GlobalTheory_RingBasics_isUnit_l
import Theorems.hex_45.hex_4a.Thm_GlobalTheory_RingIface_alg_mem_FilD_zero
import Theorems.hex_12.hex_46.Thm_GlobalTheory_RingIface_tower
import Theorems.hex_82.hex_0b.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_tower
import Theorems.hex_19.hex_3c.Thm_PrimeIsUnit_Bridge_RingBasics_isUnit_l
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_96.hex_94.Thm_ScalarTowerAlt_Bridge_tower
import Theorems.hex_85.hex_af.Thm_UnitOfRootAlt_Bridge_CrisLoc_unit_of_root
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
namespace GlobalTheory.Per
export GlobalTheory.MemLoc (Core)
variable {l : ℕ} [Fact l.Prime]
def IsStd (P : LocPrime l) (AI : LocAinf l P) : Prop := Nonempty (LocTied l P AI)
end GlobalTheory.Per
namespace GlobalTheory.MemLoc
variable {l : ℕ} [Fact l.Prime]
variable (l)
theorem isUnit_l_BdRp : IsUnit ((l : ℕ) : Per.BdRp l) := by
  have h := (GlobalTheory.RingBasics.isUnit_l l).map (algebraMap (Per.AinfP l) (Per.BdRp l))
  rwa [map_natCast] at h
theorem isUnit_l_Bcris : IsUnit ((l : ℕ) : Per.Bcris l) := by
  obtain ⟨ζ, e, h0, -, h1, hr⟩ := exists_zeta_eps l
  have he : e.untilt = 1 := Subtype.ext (by
    have := hr 0
    rw [h0, map_one] at this
    exact this)
  have hne : e ≠ 1 := by
    rintro rfl
    apply h1
    apply (algebraMap (Om l) ℂ_[l]).injective
    rw [← hr 1, map_one]
    simp [rootT]
  obtain ⟨w, hw, -⟩ := exists_mu_pow_div l e he
  have hw' : ((l : ℕ) : Per.Acris0 l) * w = algebraMap (Per.Ainf l) (Per.Acris0 l) (mu e) ^ (l - 1) :=
    Subtype.ext (by simpa using hw)
  have hm : IsUnit (((algebraMap (Per.Acris l) (Per.Bcris l)).comp (algebraMap (Per.Acris0 l) (Per.Acris l)))
      (algebraMap (Per.Ainf l) (Per.Acris0 l) (mu e))) := by
    rw [RingHom.comp_apply, ← GlobalTheory.RingIface.tower]
    exact GlobalTheory.CrisLoc.unit_of_root l e he hne
  have h2 := congrArg
    ((algebraMap (Per.Acris l) (Per.Bcris l)).comp (algebraMap (Per.Acris0 l) (Per.Acris l))) hw'
  rw [map_mul, map_natCast, map_pow] at h2
  exact isUnit_of_mul_isUnit_left (h2 ▸ hm.pow (l - 1))
def BcrisP : Type := Localization.Away ((l : ℕ) : Per.Acris l)
instance : CommRing (BcrisP l) := inferInstanceAs (CommRing (Localization.Away ((l : ℕ) : Per.Acris l)))
instance : Algebra (Per.Acris l) (BcrisP l) :=
  inferInstanceAs (Algebra (Per.Acris l) (Localization.Away ((l : ℕ) : Per.Acris l)))
instance : IsLocalization.Away ((l : ℕ) : Per.Acris l) (BcrisP l) :=
  inferInstanceAs (IsLocalization.Away _ (Localization.Away ((l : ℕ) : Per.Acris l)))
variable {l} in

def plusLift {S : Type} [CommRing S] (f : Per.Acris l →+* S) (h : IsUnit ((l : ℕ) : S)) : BcrisP l →+* S :=
  IsLocalization.Away.lift ((l : ℕ) : Per.Acris l) (g := f) (by rwa [map_natCast])
theorem isUnit_l_BcrisP : IsUnit ((l : ℕ) : BcrisP l) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := BcrisP l) ((l : ℕ) : Per.Acris l)
  rwa [map_natCast] at h
def plusToB : BcrisP l →+* Per.Bcris l :=
  plusLift (algebraMap (Per.Acris l) (Per.Bcris l)) (isUnit_l_Bcris l)
def phiP : BcrisP l →+* BcrisP l :=
  plusLift ((algebraMap (Per.Acris l) (BcrisP l)).comp (phiA l)) (isUnit_l_BcrisP l)
variable {l}
def sigP (g : Per.Gq l) : BcrisP l →+* BcrisP l :=
  plusLift ((algebraMap (Per.Acris l) (BcrisP l)).comp (sigA g)) (isUnit_l_BcrisP l)
namespace Core
variable (C : Core l)
def jP : BcrisP l →+* Per.BdRp l := plusLift C.j (isUnit_l_BdRp l)
def oD : Om l →+* Per.BdR l := (algebraMap (Per.BdRp l) (Per.BdR l)).comp C.o
def qB : ℚ_[l] →+* Per.Bcris l := C.u.comp (algebraMap ℚ_[l] ↥(MaximalUnramifiedExtension l))
def tB : Per.Bcris l := algebraMap (Per.Acris l) (Per.Bcris l) C.t
end Core
namespace Core
variable (C : Core l)
def DVR : Prop :=
  ∃ _ : IsDomain (Per.BdRp l), ∃ _ : IsDiscreteValuationRing (Per.BdRp l),
    IsLocalRing.maximalIdeal (Per.BdRp l) = Ideal.span {C.j C.t} ∧
    IsLocalRing.maximalIdeal (Per.BdRp l) = RingHom.ker (Per.θD l) ∧
    IsAdicComplete (IsLocalRing.maximalIdeal (Per.BdRp l)) (Per.BdRp l) ∧
    (∀ n : ℕ, Per.FilP l n = Ideal.span {C.j C.t ^ n}) ∧
    IsFractionRing (Per.BdRp l) (Per.BdR l)
def AwayT : Prop := IsLocalization.Away C.t (Per.Bcris l)
def PlusAwayT : Prop :=
  letI := (plusToB l).toAlgebra
  IsLocalization.Away (algebraMap (Per.Acris l) (BcrisP l) C.t) (Per.Bcris l)
def PlusInj : Prop := Function.Injective C.jP
def InvdR : Prop := ∀ (K : FinExt l) (b : Per.BdR l), (∀ g ∈ GK K, Per.σD g b = b) → ∃ x ∈ K.1, C.oD x = b
def InvB : Prop := ∀ (K : FinExt l) (b : Per.Bcris l), (∀ g ∈ GK K, Per.σB g b = b) →
  ∃ x : ↥(MaximalUnramifiedExtension l), (x : Om l) ∈ K.1 ∧ C.u x = b
def PhiInj (_C : Core l) : Prop := Function.Injective (Per.φB l)
def IotaInj : Prop := Function.Injective C.ι
def TensorInj : Prop := ∀ (m : ℕ) (x : Fin m → Om l), LinearIndependent ↥(MaximalUnramifiedExtension l) x →
  ∀ b : Fin m → Per.Bcris l, ∑ i, C.oD (x i) * C.ι (b i) = 0 → ∀ i, b i = 0
def Fund : Prop := ∀ b : Per.Bcris l, Per.φB l b = b → C.ι b ∈ Per.FilD l 0 → ∃ x : ℚ_[l], C.qB x = b
def FundOnto : Prop := ∀ w : Per.BdR l, ∃ b : Per.Bcris l, Per.φB l b = b ∧ C.ι b - w ∈ Per.FilD l 0
def OneSubPhiOnto (_C : Core l) : Prop := ∀ y : Per.Bcris l, ∃ x : Per.Bcris l, x - Per.φB l x = y
def Regular : Prop := ∀ (K : FinExt l) (b : Per.Bcris l), b ≠ 0 →
  (∀ g ∈ GK K, ∃ x : ℚ_[l], Per.σB g b = C.qB x * b) → IsUnit b
end Core
structure Fits {P : LocPrime l} {AI : LocAinf l P} (T : LocTied l P AI) (C : Core l) : Prop where

  ζ : C.ζ = P.ζQ

  ε : C.ε = AI.ε

  o : ∀ x : Om l, T.eD (algebraMap (Om l) P.R.BdR x) = C.oD x

  ι : ∀ b : P.R.B, T.eD (P.ιB b) = C.ι (T.eB b)

  u : ∀ c : ↥(MaximalUnramifiedExtension l), T.eB (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B c) = C.u c

  t : T.eB P.tB = C.tB

  χ : ∀ g : GQ l, ((P.χQ g : ℚ_[l]ˣ) : ℚ_[l]) = (((C.χ g : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l])

  σ : ∀ (K : FinExt l) (x : ↥(K0 K)) (c : ↥(MaximalUnramifiedExtension l)), (c : Om l) = (x : Om l) →
    (((P.PD K).σ x : ↥(K0 K)) : Om l) = ((C.σ c : ↥(MaximalUnramifiedExtension l)) : Om l)
example (C : Core l) : Per.θ l (xi C.ε) = 0 :=
  (theta_eq_zero_iff_xi_dvd l C.ε (core_isEps l C) _).2 dvd_rfl
example (C : Core l) : Nontrivial (BcrisP l) := ((Per.θD l).comp C.jP).domain_nontrivial
example (C : Core l) (x : ℚ_[l]) : C.ι (C.qB x) = C.oD (algebraMap ℚ_[l] (Om l) x) := C.ι_u _
example (C : Core l) (x : ℚ_[l]) : C.ι (C.qB x) ∈ Per.FilD l 0 := by
  rw [show C.ι (C.qB x) = _ from C.ι_u _]
  exact GlobalTheory.RingIface.alg_mem_FilD_zero l _
end GlobalTheory.MemLoc


