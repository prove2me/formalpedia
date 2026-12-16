-- Prove2me | Definitions.hex_4e.hex_f2.Def_Development_AutomorphicArithmetic_DivisorFrames_PosDefLetterBlockMatrix
-- name    : Development_AutomorphicArithmetic_DivisorFrames_PosDefLetterBlockMatrix
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:46:32.535157+00:00
-- url     : https://prove2.me/theorems/4ef2c814-1844-59de-9f67-5f1d283a91d7
-- title:
--   Pos Def Letter Block Matrix
-- statement:
--   Definitions and structural lemmas for Pos Def Letter Block Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/PosDefLetterBlockMatrix.lean

import Mathlib
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_14.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCombinationCoeffUnique
import Definitions.hex_2d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetBlockChangeOfBasisViaTwoFamiliesImplicit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.GradedNorm
open scoped ComplexOrder


