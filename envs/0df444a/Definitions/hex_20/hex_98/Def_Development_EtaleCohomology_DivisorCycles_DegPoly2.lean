-- Prove2me | Definitions.hex_20.hex_98.Def_Development_EtaleCohomology_DivisorCycles_DegPoly2
-- name    : Development_EtaleCohomology_DivisorCycles_DegPoly2
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:48:02.202933+00:00
-- url     : https://prove2.me/theorems/20983a8b-af91-5a41-b481-bf353c8ca8d3
-- title:
--   Deg Poly2
-- statement:
--   Definitions and structural lemmas for Deg Poly2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DegPoly2.lean

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
namespace LateralTheory.DivDb.DegPoly₂
noncomputable def gen (C : Type) [Field C] (N : ℕ) : Mat (MP C N) N :=
  Matrix.of fun i j => MvPolynomial.X (i, j)
noncomputable def fam (C : Type) [Field C] (N n : ℕ) : Set (MP C N) :=
  Set.range fun l : Fin (n+1) → Fin N × Fin N =>
    (Matrix.of fun a b : Fin (n+1) => (gen C N ^ (b : ℕ)) (l a).1 (l a).2).det
end LateralTheory.DivDb.DegPoly₂


