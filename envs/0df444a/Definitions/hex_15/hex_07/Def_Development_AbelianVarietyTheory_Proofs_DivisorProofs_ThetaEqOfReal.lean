-- Prove2me | Definitions.hex_15.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEqOfReal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEqOfReal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T21:38:24.01829+00:00
-- url     : https://prove2.me/theorems/150716a7-dbb2-55f5-a2ad-25cecffe4ed4
-- title:
--   Theta Eq Of Real
-- statement:
--   Definitions and structural lemmas for Theta Eq Of Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaEqOfReal.lean

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_ce.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEqZeroOfReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdTh
end GlobalTheory.AdTh


