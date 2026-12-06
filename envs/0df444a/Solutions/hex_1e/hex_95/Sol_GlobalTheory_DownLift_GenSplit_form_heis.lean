-- Prove2me | solution 1 for GlobalTheory.DownLift.GenSplit.form_heis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:25:13.514993+00:00
-- url     : https://prove2.me/submissions/c2856461-acec-4d24-b7cf-42f9372e3522

import Mathlib
import Definitions.hex_2a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankWeightComponentEq
import Definitions.hex_39.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParahoricSchwartzVanishOffTranslates
import Definitions.hex_b0.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesModUniformizerPowMatricesStatement
import Definitions.hex_6a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CongruenceInvariantConstOnFrameTranslateStatement
import Definitions.hex_77.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameTranslateLatticeCosetSubsetStatement
import Definitions.hex_36.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCosetTranslateMemOfCoverStatement
import Definitions.hex_d7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceAdjointMatrixIsCoordinateEquivariant
import Definitions.hex_d8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentPrimeProjectionCorrespondence
import Definitions.hex_7a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DegreeOnePrimeReductionSplitPlaceDictionary
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacter
import Definitions.hex_df.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameAtOfUnrAt
import Definitions.hex_12.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrameStatement
import Definitions.hex_a4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelCharactersRamificationLevelPlaces
import Definitions.hex_0b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFunctionZeroOfInvariantFunctionals
import Definitions.hex_52.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PostOnGaLMemGoodPart
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_37.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionLevelAndSchrodingerBoundedSupportStatement
import Definitions.hex_63.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeparatingCharacterConjugateHalfSplitStatement
import Definitions.hex_77.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteFourierExpansionConjugateHalfSplitPlaceStatement
import Definitions.hex_52.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSupportedAtSplitPlaceUnitaryMatrixEqStatement
import Definitions.hex_ce.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceUnitaryIntegralMatrixKeepsLatticeStatement
import Definitions.hex_10.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchrodingerFunctionInvariantTypePrimeStatement
import Definitions.hex_ce.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchrodingerHyperplaneAveragesVanishStatement
import Definitions.hex_15.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CmPlaceOperatorPreservesTypeAveragesShapeStatement
import Definitions.hex_1b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeisenbergRelationsExtendToPlaceCommonEigenStatement
import Definitions.hex_73.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypePrimeFixedThetaVectorSchrodingerIndicatorStatement
import Definitions.hex_31.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGenerationThetaFunAtTypePrime
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_FinTranslate_isTheta_heisO_fin
import Theorems.hex_32.hex_15.Thm_GlobalTheory_InertLoc_Chart_half_fin
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_7f.hex_a2.Thm_GlobalTheory_SplitScalar_half_fin
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_SplitScalar_heisO_comm
import Theorems.hex_b6.hex_6b.Thm_GlobalTheory_SplitScalar_isSplitIdem_conj
import Theorems.hex_d9.hex_8e.Thm_GlobalTheory_ThetaStalk_heisO_comm
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (FinPl idem SplitProj IsIdemOf IsProjAt adjCo grpCo frCo)
open GlobalTheory.DownLift.GenSplit
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.GenSplit
open GlobalTheory.SplitScalar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable {ψ : AddChar (AF D.host.F) ℂ} {S T' : HSp D} {e : Formalism.L2.Theta.AE D}
namespace GlobalTheory.DownLift.GenSplit
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (he : IsSplitIdem D e) {ℓ : (WO S T' → ℂ) →ₗ[ℂ] ℂ} (hℓ : InvForm ψ S T' e ℓ)
    {f : WO S T' → ℂ} (hf : IsThetaFunO ψ S T' f) {x y : WO S T'} (hx : IsHalf (cA D e) x) (hy : IsHalf e y) :
    ℓ (heisO ψ S T' x (heisO ψ S T' y f)) = ψ (symplO S T' x y) * ℓ (heisO ψ S T' x f) := by
  rw [heisO_comm, map_smul, smul_eq_mul,
    hℓ y hy _ (GlobalTheory.FinTranslate.isTheta_heisO_fin hψ.1 (half_fin (isSplitIdem_conj he) hx) hf)]
end GlobalTheory.DownLift.GenSplit
