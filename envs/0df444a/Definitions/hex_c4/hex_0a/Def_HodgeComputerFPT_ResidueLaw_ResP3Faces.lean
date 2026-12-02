-- Prove2me | Definitions.hex_c4.hex_0a.Def_HodgeComputerFPT_ResidueLaw_ResP3Faces
-- name    : HodgeComputerFPT_ResidueLaw_ResP3Faces
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:25:10.241936+00:00
-- url     : https://prove2.me/theorems/c40a8975-eb6b-5664-81e8-6bfecf875829
-- title:
--   HodgeComputer definitions: ResidueLaw ResP3Faces
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_ResidueLaw_ResP3Faces` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptResidueLaw.lean

import Definitions.hex_f3.hex_16.Def_HodgeComputerFPT_ResidueLaw_P3Trace

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open HodgeComputer.CechDeRham FptCyclicHomotopy

namespace FptResidueLaw

universe u

/-- Internal Prop bundle for Čech-face vanishing `resP3Raw_face_zero` on `ℙ³`. -/
structure ResidueLawResP3FacesProp : Prop where
  resP3Raw_face_zero : ∀ (K : Type u) [Field K] [CharZero K] (k : Fin 4)
    (ω : deRhamSec (sP3 K) ((p3StdCover K).inter (p3Id4 K ∘ k.succAbove)) 3),
    laurent3Residue K
      (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
        (deRhamSecRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k) 3 ω)) = 0

end FptResidueLaw


