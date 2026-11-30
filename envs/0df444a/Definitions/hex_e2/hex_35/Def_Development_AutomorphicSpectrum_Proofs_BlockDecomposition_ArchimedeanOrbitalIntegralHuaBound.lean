-- Prove2me | Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanOrbitalIntegralHuaBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanOrbitalIntegralHuaBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:45:05.997135+00:00
-- url     : https://prove2.me/theorems/e2355010-040a-56fc-818f-8e22fe13537f
-- title:
--   Archimedean Orbital Integral Hua Bound
-- statement:
--   Definitions and structural lemmas for Archimedean Orbital Integral Hua Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanOrbitalIntegralHuaBound.lean

import Mathlib
import Definitions.hex_70.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableHermC
import Definitions.hex_23.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TupCoordApply
import Definitions.hex_7c.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSeminormDiffSLe
import Definitions.hex_e1.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetConjUnitary
import Definitions.hex_4a.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PiDens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory.CompanionTheory.SiegelND.Integ.Arch
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound
def sesq {n M : ℕ} (J : Matrix (Fin M) (Fin M) ℂ) (b : Matrix (Fin n) (Fin n) ℂ)
    (X Y : Fin n → Fin M → ℂ) : ℂ :=
  ∑ i, ∑ c, ∑ j, ∑ a, (starRingEnd ℂ) (X c i) * J i j * b a c * Y a j
end GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound


