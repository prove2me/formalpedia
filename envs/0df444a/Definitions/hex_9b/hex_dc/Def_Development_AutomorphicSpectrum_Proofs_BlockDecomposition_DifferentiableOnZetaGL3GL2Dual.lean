-- Prove2me | Definitions.hex_9b.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnZetaGL3GL2Dual
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnZetaGL3GL2Dual
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:23:48.52952+00:00
-- url     : https://prove2.me/theorems/9bdcd550-0fb2-54ca-b0dc-43226a4e173e
-- title:
--   Differentiable On Zeta GL3 GL2 Dual
-- statement:
--   Definitions and structural lemmas for Differentiable On Zeta GL3 GL2 Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnZetaGL3GL2Dual.lean

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_eb.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnLaplaceIntegralRightHalfStatement
import Definitions.hex_34.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableModulusPowOnBoundedUnitsStatement
import Definitions.hex_e2.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWhittakerIwasawaCoordinatesStatement
import Definitions.hex_cb.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDualRankinSelbergIntegrandStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
noncomputable section
namespace GlobalTheory.CompanionTheory.DualHolo
section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
end
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
def gI (W : GL (Fin 3) F → ℂ) (W' : GL (Fin 2) F → ℂ) (p : Fˣ × Fˣ × GL (Fin 2) F) : ℂ :=
  GL2LocalData.dW3 W (GL2LocalData.em (dg2 (p.1 * p.2.1) p.2.1 * p.2.2)) * GL2LocalData.dW2 W' (dg2 (p.1 * p.2.1) p.2.1 * p.2.2) *
    mp p.1 (-(3 / 2)) * mp p.2.1 (-1)
def lI (p : Fˣ × Fˣ × GL (Fin 2) F) : ℝ :=
  Real.log (modulus (p.1 : F) : ℝ) + 2 * Real.log (modulus (p.2.1 : F) : ℝ)
end GlobalTheory.CompanionTheory.DualHolo


