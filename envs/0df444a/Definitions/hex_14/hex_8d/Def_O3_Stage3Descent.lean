-- Prove2me | Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
-- name    : O3_Stage3Descent
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:11:35.357097+00:00
-- url     : https://prove2.me/theorems/148d0d7e-a2a6-5479-8070-6c703c38c44d
-- title:
--   Stage3 Descent
-- statement:
--   Definitions and structural lemmas for Stage3 Descent, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3Descent.lean

import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
import Mathlib.Analysis.Convex.Deriv
set_option autoImplicit true
namespace O3
namespace Stage3Anchor
noncomputable def objectiveLine {d : ℕ} (f : Vec d → ℝ)
    (x y : Vec d) (t : ℝ) : ℝ :=
  f (AffineMap.lineMap x y t)
noncomputable def smoothPathRemainder {d : ℕ} (p L : ℝ)
    (f : Vec d → ℝ) (grad : Vec d → Vec d) (x y : Vec d) (t : ℝ) : ℝ :=
  let h := y - x
  objectiveLine f x y t - t * pairing (grad x) h -
    (L / 2) * t ^ (2 : ℕ) * (lpNorm p h) ^ (2 : ℕ)
noncomputable def smoothPathRemainderDeriv {d : ℕ} (p L : ℝ)
    (grad : Vec d → Vec d) (x y : Vec d) (t : ℝ) : ℝ :=
  let h := y - x
  pairing (grad (AffineMap.lineMap x y t)) h - pairing (grad x) h -
    L * t * (lpNorm p h) ^ (2 : ℕ)
end Stage3Anchor
end O3


