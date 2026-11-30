-- Prove2me | Definitions.hex_82.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetSnocTriangular
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetSnocTriangular
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:15:00.885518+00:00
-- url     : https://prove2.me/theorems/820ffe78-ba19-4277-956a-3c820138359d
-- title:
--   Gram Det Snoc Triangular
-- statement:
--   Definitions and structural lemmas for Gram Det Snoc Triangular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetSnocTriangular.lean

import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
open scoped Matrix
namespace GlobalTheory
section GramTri
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
def triChangeMatrix {i : ℕ} (d : Fin i → K) (c : Fin (i + 1) → K) :
    Matrix (Fin (i + 1)) (Fin (i + 1)) K :=
  Matrix.of fun k j => Fin.snoc (α := fun _ => K) (fun j' => if k = j'.castSucc then d j' else 0) (c k) j
end GramTri
end GlobalTheory


