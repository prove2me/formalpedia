-- Prove2me | Definitions.hex_47.hex_06.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ColumnExactZeroOfTotalExactOfVerticalZero
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ColumnExactZeroOfTotalExactOfVerticalZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:40:36.864133+00:00
-- url     : https://prove2.me/theorems/4706165a-5f35-51d1-949c-25d46e7fae01
-- title:
--   Column Exact Zero Of Total Exact Of Vertical Zero
-- statement:
--   Definitions and structural lemmas for Column Exact Zero Of Total Exact Of Vertical Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ColumnExactZeroOfTotalExactOfVerticalZero.lean

import Mathlib
import Definitions.hex_5b.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_FaceRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut UpperTheory.Et.Prd
namespace UpperTheory.ExtensionByZero
noncomputable def ext0 (C : DC) (s : ℤ) (a : C.A 0 s) : C.Tot
  | 0, t => (Pi.single s a : ∀ t, C.A 0 t) t
  | _ + 1, _ => 0
end UpperTheory.ExtensionByZero


