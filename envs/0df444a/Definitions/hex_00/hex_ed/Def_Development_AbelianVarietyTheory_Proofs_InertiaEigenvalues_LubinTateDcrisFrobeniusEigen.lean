-- Prove2me | Definitions.hex_00.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateDcrisFrobeniusEigen
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateDcrisFrobeniusEigen
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:23:27.076172+00:00
-- url     : https://prove2.me/theorems/00edfa6c-0e67-5ffe-9637-7a5b14f613f8
-- title:
--   Lubin Tate Dcris Frobenius Eigen
-- statement:
--   Definitions and structural lemmas for Lubin Tate Dcris Frobenius Eigen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTateDcrisFrobeniusEigen.lean

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_bc.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusLiftLubinTateStatement
import Definitions.hex_13.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaOfTiltCompatibleSequenceStatement
import Definitions.hex_77.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusCompatibleThetaZeroStatement
import Definitions.hex_da.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompatiblePowerSeriesValueStatement
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateTorsionSequenceStatement
import Definitions.hex_f4.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorInjectiveUnitRep
import Definitions.hex_ae.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusOrderOnMaxUnramified
import Definitions.hex_73.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EvaluationPowerSeriesShiftStatement
import Definitions.hex_cc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingNoZeroDivisorsStatement
import Definitions.hex_3b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaExtensionToCompleteStatement
import Definitions.hex_56.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnramifiedWittElementEq
import Definitions.hex_12.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodTensorMapInjective
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
namespace GlobalTheory.PZ.ColmezVec
section Abstract
variable {G : Type} [Group G] {Q K₀ K : Type} [Field Q] [Field K₀] [Field K]
    [Algebra Q K₀] [Algebra Q K] [Algebra K₀ K] [IsScalarTower Q K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Q B] [Algebra K₀ B] [IsScalarTower Q K₀ B]
    [Algebra Q BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Q K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Q K₀ BdR]
    (PD : PeriodData G Q K₀ K B BdR)
theorem pow_phi_algebraMap (k : ℕ) (c : K₀) : (PD.φ ^ k) (algebraMap _ B c) = algebraMap _ B ((⇑PD.σ)^[k] c) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', AlgHom.mul_apply, ih, PD.φ_K₀, Function.iterate_succ_apply']
def phiPow (f : ℕ) (hσ : ∀ c, (⇑PD.σ)^[f] c = c) : B →ₐ[K₀] B where
  toRingHom := (PD.φ ^ f).toRingHom
  commutes' := fun c => (pow_phi_algebraMap PD _ c).trans (congrArg _ (hσ c))
end Abstract
section Tied
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (T : LocTied l P AI) (K : FinExt l)
end Tied
end GlobalTheory.PZ.ColmezVec
end


