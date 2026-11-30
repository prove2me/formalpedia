-- Prove2me | Definitions.hex_c3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMoveLiftCongruentModIdeal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMoveLiftCongruentModIdeal
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T21:46:21.174959+00:00
-- url     : https://prove2.me/theorems/c3567552-bbbc-554b-ab03-57c730204cc3
-- title:
--   Level Move Lift Congruent Mod Ideal
-- statement:
--   Definitions and structural lemmas for Level Move Lift Congruent Mod Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMoveLiftCongruentModIdeal.lean

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_e1.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeRationalTranslateInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2 Formalism.L2.Theta Formalism.L2.Pj
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.LevelMoveCong
open scoped TensorProduct
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
end Gen
end GlobalTheory.LevelMoveCong
namespace GlobalTheory.LevelMoveCong
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2 Formalism.L2.Theta Formalism.L2.Pj
open scoped TensorProduct Matrix
end GlobalTheory.LevelMoveCong


