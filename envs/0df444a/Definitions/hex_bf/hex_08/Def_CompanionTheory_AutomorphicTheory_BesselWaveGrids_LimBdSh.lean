-- Prove2me | Definitions.hex_bf.hex_08.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_LimBdSh
-- name    : CompanionTheory_AutomorphicTheory_BesselWaveGrids_LimBdSh
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T15:24:09.251738+00:00
-- url     : https://prove2.me/theorems/bf087c87-16e2-5bfe-8543-8799154cfbff
-- title:
--   Lim Bd Sh
-- statement:
--   Definitions and structural lemmas for Lim Bd Sh, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/LimBdSh.lean

import Definitions.hex_31.hex_9e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Assemble
import Definitions.hex_0a.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Cut_BPEq
import Definitions.hex_26.hex_37.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_LettersPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace CompanionTheory.WaveGrid.LimSh
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq PI.UpqRep Matrix CompanionTheory.LimBd.Main
open scoped InnerProductSpace
variable {P : M.Par} {Wp Wq Wq' : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [NormedAddCommGroup Wq'] [InnerProductSpace ℂ Wq'] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] [FiniteDimensional ℂ Wq'] {u u' : ℕ → ℝ}
end CompanionTheory.WaveGrid.LimSh


