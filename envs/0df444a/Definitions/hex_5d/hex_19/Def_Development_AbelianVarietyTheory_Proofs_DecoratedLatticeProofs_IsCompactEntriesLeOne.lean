-- Prove2me | Definitions.hex_5d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCompactEntriesLeOne
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCompactEntriesLeOne
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:15:25.643507+00:00
-- url     : https://prove2.me/theorems/5d19d613-877b-595e-b5ca-a7f360dd9cef
-- title:
--   Is Compact Entries Le One
-- statement:
--   Definitions and structural lemmas for Is Compact Entries Le One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsCompactEntriesLeOne.lean

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_ac.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockSubstitutionIdentitiesStatement
import Definitions.hex_28.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsInvertibleFamilyEvalSpanStatement
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeylDeterminantTwistTensorFiniteDimensionalStablStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.KJInf
variable {ι : Type} [Fintype ι] {a b : ℕ}
end GlobalTheory.KJInf
end


