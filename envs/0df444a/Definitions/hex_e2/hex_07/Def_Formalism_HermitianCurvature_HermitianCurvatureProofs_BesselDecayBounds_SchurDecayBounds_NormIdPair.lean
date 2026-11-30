-- Prove2me | Definitions.hex_e2.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_NormIdPair
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_NormIdPair
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T15:55:48.274171+00:00
-- url     : https://prove2.me/theorems/e2070644-b30e-5e89-9bc4-e2bde8d90764
-- title:
--   Norm Id Pair
-- statement:
--   Definitions and structural lemmas for Norm Id Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/SchurDecayBounds/NormIdPair.lean

import Definitions.hex_c3.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_NormIdCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
namespace PI.WBL.NIS
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL PI.WBL.FSW
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp]
end PI.WBL.NIS


