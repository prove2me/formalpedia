-- Prove2me | Definitions.hex_89.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeStepCoordinateVectors
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeStepCoordinateVectors
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:30:58.68431+00:00
-- url     : https://prove2.me/theorems/899dcbe8-a40e-50d3-9713-3c166912ab8b
-- title:
--   Lie Lattice Step Coordinate Vectors
-- statement:
--   Definitions and structural lemmas for Lie Lattice Step Coordinate Vectors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieLatticeStepCoordinateVectors.lean

import Mathlib
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
import Definitions.hex_3a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.LieRead
namespace GlobalTheory.LieRead.StepLetters
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
end GlobalTheory.LieRead.StepLetters
end


