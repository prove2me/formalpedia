-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.Stab.eq_one_of_le_of_inv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:51:21.433931+00:00
-- url     : https://prove2.me/submissions/dfca4090-af90-492b-855d-b3336bd320df

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_70.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedThetaValueIndicator
import Definitions.hex_db.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralBasisLocalIntegrality
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_3c.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteNormOneUnitsTrivialValuation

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
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.Stab
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.FexTheta.Stab
theorem _root_.solution {a : WithZero (Multiplicative ℤ)} (ha : a ≠ 0) (h1 : a ≤ 1) (h2 : a⁻¹ ≤ 1) : a = 1 :=
  le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 ha)).1 h2)
end GlobalTheory.CompanionTheory.FexTheta.Stab
