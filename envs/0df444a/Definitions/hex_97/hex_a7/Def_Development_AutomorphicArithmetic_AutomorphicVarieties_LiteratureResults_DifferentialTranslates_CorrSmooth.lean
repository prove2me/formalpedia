-- Prove2me | Definitions.hex_97.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_CorrSmooth
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_CorrSmooth
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T14:32:43.27318+00:00
-- url     : https://prove2.me/theorems/97a75a7e-84c4-516d-928d-98baeff3ef56
-- title:
--   Corr Smooth
-- statement:
--   Definitions and structural lemmas for Corr Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/CorrSmooth.lean

import Definitions.hex_24.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_SecondFromFirstStatement
import Definitions.hex_9e.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_LocSec
import Definitions.hex_00.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_EvFacts
import Definitions.hex_d1.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_MatSmooth
import Definitions.hex_ce.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_AltSmooth
import Definitions.hex_cc.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_ApplySmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af
open scoped TensorProduct ContDiff
namespace UpperTheory.V.Lit.Dr
variable {E : Type} [Field E] [NumberField E] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
end UpperTheory.V.Lit.Dr


