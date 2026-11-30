-- Prove2me | Definitions.hex_88.hex_b2.Def_ReciprocityTheory_SemistableReduction_BWPolyC
-- name    : ReciprocityTheory_SemistableReduction_BWPolyC
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T10:14:30.973841+00:00
-- url     : https://prove2.me/theorems/88b2b9e4-e86a-4536-bc58-efb61a48ae21
-- title:
--   BWPoly C
-- statement:
--   Definitions and structural lemmas for BWPoly C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/BWPolyC.lean

import Definitions.hex_e1.hex_8a.Def_ReciprocityTheory_SemistableReduction_TorsionNonvanishStatement
import Definitions.hex_f4.hex_85.Def_ReciprocityTheory_SemistableReduction_BWPolyA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.MultiplicativeHeights
open Polynomial
def bwpMat {p : ℕ} (z : Fin p × Fin p → ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i j => z (i, j)
def bwpId (p : ℕ) : Fin p × Fin p → ℂ := fun ij => if ij.1 = ij.2 then 1 else 0
end ReciprocityTheory.MultiplicativeHeights


