-- Prove2me | Definitions.hex_b2.hex_ad.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_FourLeOfFive
-- name    : CompanionTheory_AutomorphicTheory_BesselWaveGrids_FourLeOfFive
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T19:12:49.892603+00:00
-- url     : https://prove2.me/theorems/b2ad8c55-7c58-5625-9887-bc937dfeed4d
-- title:
--   Four Le Of Five
-- statement:
--   Definitions and structural lemmas for Four Le Of Five, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/FourLeOfFive.lean

import Definitions.hex_ff.hex_9d.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_Bridge
import Definitions.hex_77.hex_f1.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_NqMovedExample
import Definitions.hex_04.hex_4f.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_InterlacingGrids_ProgYInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Finset GroundTheory.BlockD.FourierDecayAlt.WaveGridLiftGrid
noncomputable def gridY (P : M.Par) (l N : ℕ) : Finset ℝ := progY (2 - max (P.u l) (P.u' l)) (N * (2 * P.r + 1))
noncomputable def gridΛ (P : M.Par) (b : ℝ) (N : ℕ) : ℝ :=
  max 1 (Real.sqrt ((4 / 3 : ℝ) ^ N * (b ^ (8 * P.r + 20) / (P.T * P.T'))))
section grid
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end grid
end CompanionTheory.WaveGrid


