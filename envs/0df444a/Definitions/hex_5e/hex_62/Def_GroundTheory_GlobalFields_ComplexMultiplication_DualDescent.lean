-- Prove2me | Definitions.hex_5e.hex_62.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescent
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_DualDescent
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T00:53:30.009421+00:00
-- url     : https://prove2.me/theorems/5e62c5c4-4b82-52db-bc9b-136f939f713a
-- title:
--   Dual Descent
-- statement:
--   Definitions and structural lemmas for Dual Descent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DualDescent.lean

import Mathlib
import Definitions.hex_0b.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescentBase
import Definitions.hex_90.hex_6d.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDescent
import Theorems.hex_5e.hex_ff.Thm_GroundTheory_Global_ffMap_algebraMap_eq_bcEmb
import Theorems.hex_49.hex_45.Thm_GroundTheory_Global_isGenPt_dualPtOver
import Theorems.hex_78.hex_e1.Thm_GroundTheory_Global_map_bcEmb_dualPtOver

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open Polynomial GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff)
universe u
section AlgClosed
variable {K : Type u} [Field K] [IsAlgClosed K] [DecidableEq K]
  {A B C : WeierstrassCurve K} [A.IsElliptic] [B.IsElliptic] [C.IsElliptic]
end AlgClosed
section DualOver
variable {F : Type u} [Field F] {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
  [E''.IsElliptic]
theorem respectsAdd_dualPtOver (φ : Isogeny E E') : RespectsAdd E' E (dualPtOver φ) := by
  classical
  have hQ := isGenPt_dualPtOver φ
  have hxy : ∀ Q : (E.baseChange E'.toAffine.FunctionField).toAffine.Point, IsGenPt E Q →
      xOf _ (Point.map (W' := E) (bcEmb (F' := AlgebraicClosure F) E') Q :
        ((E.baseChange (AlgebraicClosure F)).baseChange
          (E'.baseChange (AlgebraicClosure F)).toAffine.FunctionField).toAffine.Point) =
        bcEmb (F' := AlgebraicClosure F) E' (xOf _ Q) ∧
      yOf _ (Point.map (W' := E) (bcEmb (F' := AlgebraicClosure F) E') Q :
        ((E.baseChange (AlgebraicClosure F)).baseChange
          (E'.baseChange (AlgebraicClosure F)).toAffine.FunctionField).toAffine.Point) =
        bcEmb (F' := AlgebraicClosure F) E' (yOf _ Q) := by
    intro Q hQ
    cases Q with
    | zero => exact hQ.elim
    | some x y h => exact ⟨rfl, rfl⟩
  refine respectsAdd_of_map (algebraMap F (AlgebraicClosure F))
    (isogBaseChange (F' := AlgebraicClosure F) φ).dual (isGenPt_ne_zero E hQ) ?_ ?_
  · rw [ffMap_algebraMap_eq_bcEmb]
    show _ = xOf _ (isogBaseChange (F' := AlgebraicClosure F) φ).dual.1
    rw [← map_bcEmb_dualPtOver]
    exact ((hxy _ hQ).1).symm
  · rw [ffMap_algebraMap_eq_bcEmb]
    show _ = yOf _ (isogBaseChange (F' := AlgebraicClosure F) φ).dual.1
    rw [← map_bcEmb_dualPtOver]
    exact ((hxy _ hQ).2).symm
noncomputable def dualOver (φ : Isogeny E E') : Isogeny E' E :=
  ⟨dualPtOver φ, (isIsogeny_iff _).mpr ⟨isGenPt_dualPtOver φ, respectsAdd_dualPtOver φ⟩⟩
end DualOver
end GroundTheory.Global


