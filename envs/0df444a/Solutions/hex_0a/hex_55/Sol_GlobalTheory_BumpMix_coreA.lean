-- Prove2me | solution 1 for GlobalTheory.BumpMix.coreA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:41:44.579485+00:00
-- url     : https://prove2.me/submissions/79da8f41-b3af-46bc-b4ce-1d7a63485b49

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_1f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictionDownWittTowerSurjective
import Definitions.hex_19.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittExtensionSumMulMiddleCoordinate
import Definitions.hex_ef.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PoincareSumOverRationalHomThetaLawZeroCoreStatement
import Definitions.hex_f4.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousPoincareSumOverRationalHomBumpStatement
import Definitions.hex_fa.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PoincareSumHalfWittHeisenbergLevelOfZeroCoreStatement
import Definitions.hex_c9.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContDiffPoincareSumOverRationalHomRealDirectionsStatement
import Definitions.hex_ab.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedCoordinatePoincareSumHalfWittEqBumpStatement
import Definitions.hex_87.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaFunctionMixedCoordinateBumpMulCore
import Theorems.hex_55.hex_0a.Thm_GlobalTheory_T_contDiff_poincareSumOverRationalHom_realDirections
import Theorems.hex_c7.hex_42.Thm_GlobalTheory_T_continuous_poincareSumOverRationalHom_bump
import Theorems.hex_0b.hex_1a.Thm_GlobalTheory_T_mixedCoordinate_poincareSum_halfWitt_eq_bump
import Theorems.hex_f9.hex_be.Thm_GlobalTheory_T_poincareSumHalfWitt_heisenberg_level_of_zero_core
import Theorems.hex_68.hex_c8.Thm_GlobalTheory_T_poincareSumOverRationalHom_thetaLaw_zeroCore


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.BumpMix
namespace GlobalTheory.BumpMix
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (H Z T : HSp D) (ρ : ℕ) (dH : HypDec H Z ρ), Z.rank = 0 → ∀ (v : VolM D T.rank ρ) (β : Mx D T.rank ρ → ℂ), IsBump β → ∃ f, IsThetaFunO ψ H T f ∧ ∀ x, dH.mixS T ψ v.μ v.𝓕 f x 0 = β x := by
  intro D ψ hψ H Z T ρ dH hZ v β hβ
  exact ⟨poinX ψ dH T β, ⟨GlobalTheory.T.poincareSumOverRationalHom_thetaLaw_zeroCore D ψ hψ H Z T ρ dH hZ β, GlobalTheory.T.poincareSumHalfWitt_heisenberg_level_of_zero_core D ψ hψ H Z T ρ dH hZ β hβ,
    GlobalTheory.T.continuous_poincareSumOverRationalHom_bump D ψ hψ H Z T ρ dH β hβ, GlobalTheory.T.contDiff_poincareSumOverRationalHom_realDirections D ψ hψ H Z T ρ dH β hβ⟩, GlobalTheory.T.mixedCoordinate_poincareSum_halfWitt_eq_bump D ψ hψ H Z T ρ dH v β hβ⟩
end GlobalTheory.BumpMix
