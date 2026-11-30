-- Prove2me | Definitions.hex_a1.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealLineLatticeIndex
-- name    : Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealLineLatticeIndex
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:07:45.149713+00:00
-- url     : https://prove2.me/theorems/a1f1f336-461e-43d4-a89d-6eae253ed781
-- title:
--   Ideal Line Lattice Index
-- statement:
--   Definitions and structural lemmas for Ideal Line Lattice Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/IdealLineLatticeIndex.lean

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_b7.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIdealIndexPlaces
import Definitions.hex_bd.hex_7c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_IntegerSmulEqAlgebraMapSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GroundTheory.Heights₂.Heights
open scoped nonZeroDivisors
namespace GlobalTheory.CompanionTheory.Adelic.SatLine
section aux
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
end aux
end GlobalTheory.CompanionTheory.Adelic.SatLine


