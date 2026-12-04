-- Prove2me | solution 1 for GlobalTheory.HeightUnique.exists_right_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:16:37.578637+00:00
-- url     : https://prove2.me/submissions/37069a1b-9832-421d-956a-0e90735e81b3

import Mathlib
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField GlobalTheory.ChowHt GlobalTheory.Adelic MvPolynomial ReciprocityTheory.MultiplicativeHeights
open GlobalTheory GlobalTheory.HeightUnique
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial
set_option autoImplicit false
namespace GlobalTheory.HeightUnique
namespace _root_.GlobalTheory.HeightUnique
theorem _root_.solution {F : Type} [Field F] {N n : ℕ} {w : Matrix (Fin N) (Fin n) F}
    (hw : Submodule.span F (Set.range w.col) = ⊤) : ∃ P : Matrix (Fin n) (Fin N) F, w * P = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective w.mulVecLin
    (by rw [Matrix.range_mulVecLin, hw])
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have key := congrArg LinearMap.toMatrix' hg
  have hw' : LinearMap.toMatrix' w.mulVecLin = w := (LinearEquiv.eq_symm_apply LinearMap.toMatrix').mp rfl
  rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, hw'] at key
end _root_.GlobalTheory.HeightUnique
end GlobalTheory.HeightUnique
