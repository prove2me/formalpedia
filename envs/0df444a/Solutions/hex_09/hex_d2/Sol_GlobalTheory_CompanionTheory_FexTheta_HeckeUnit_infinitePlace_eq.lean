-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.HeckeUnit.infinitePlace_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:59:33.659811+00:00
-- url     : https://prove2.me/submissions/65eb8ee1-8542-4c48-875e-c3754d27e62e

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_6b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularGroup
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_19.hex_f1.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInfinite
import Definitions.hex_d3.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductFormulaGlobalCharacter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.HeckeUnit
open GlobalTheory.CompanionTheory.PlaceBlocks
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.FexTheta.HeckeUnit
theorem _root_.solution (h2 : Module.finrank ℚ K = 2) [IsTotallyComplex K] (w : InfinitePlace K) :
    w = Classical.arbitrary (InfinitePlace K) := by
  have h1 : Module.finrank ℚ K = 2 * InfinitePlace.nrComplexPlaces K := IsTotallyComplex.finrank K
  have hc : Fintype.card (InfinitePlace K) = 1 := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero]
    omega
  exact Fintype.card_le_one_iff.mp hc.le _ _
end GlobalTheory.CompanionTheory.FexTheta.HeckeUnit
