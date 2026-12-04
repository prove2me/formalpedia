-- Prove2me | Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EvGSDOkOfEqOne
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EvGSDOkOfEqOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:13:30.007012+00:00
-- url     : https://prove2.me/theorems/927fa432-01a9-5012-8b88-9c160d77834c
-- title:
--   Ev GSDOk Of Eq One
-- statement:
--   Definitions and structural lemmas for Ev GSDOk Of Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EvGSDOkOfEqOne.lean

import Mathlib
import Definitions.hex_2e.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColHeightWith
import Definitions.hex_e2.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SlopeStep
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CoreHt
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds
end GlobalTheory.CoreHt


