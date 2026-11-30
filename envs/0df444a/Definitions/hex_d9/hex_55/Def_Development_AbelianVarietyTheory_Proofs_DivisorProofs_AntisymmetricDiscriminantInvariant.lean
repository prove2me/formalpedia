-- Prove2me | Definitions.hex_d9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymmetricDiscriminantInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymmetricDiscriminantInvariant
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:14:06.353254+00:00
-- url     : https://prove2.me/theorems/d955b5c0-eeca-4113-941b-da160611ee99
-- title:
--   Antisymmetric Discriminant Invariant
-- statement:
--   Definitions and structural lemmas for Antisymmetric Discriminant Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntisymmetricDiscriminantInvariant.lean

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
namespace GlobalTheory.FlagPoly.DiscLin
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
end GlobalTheory.FlagPoly.DiscLin


