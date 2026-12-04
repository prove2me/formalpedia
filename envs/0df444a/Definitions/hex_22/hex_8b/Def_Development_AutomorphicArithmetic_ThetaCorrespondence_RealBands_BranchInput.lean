-- Prove2me | Definitions.hex_22.hex_8b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BranchInput
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BranchInput
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T15:38:03.591172+00:00
-- url     : https://prove2.me/theorems/228bcc9b-ec89-5a88-8aae-a24f75acd793
-- title:
--   Branch Input
-- statement:
--   Definitions and structural lemmas for Branch Input, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/BranchInput.lean

import Mathlib
import Definitions.hex_7a.hex_9c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BranchDefs
import Definitions.hex_ad.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealInputOfBranching
import Definitions.hex_78.hex_af.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BranchSmooth
import Definitions.hex_d8.hex_92.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BranchVol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell GlobalTheory.SepReal UpperTheory.Lit.Branch
open scoped InnerProductSpace


