-- Prove2me | Definitions.hex_74.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MoveStepOfFamily
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MoveStepOfFamily
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T21:08:57.891246+00:00
-- url     : https://prove2.me/theorems/74d7e4f6-cdcc-59a1-abca-732680cb04aa
-- title:
--   Move Step Of Family
-- statement:
--   Definitions and structural lemmas for Move Step Of Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MoveStepOfFamily.lean

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_b8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemMulLatIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.ThetaMove
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
end GlobalTheory.ThetaMove


