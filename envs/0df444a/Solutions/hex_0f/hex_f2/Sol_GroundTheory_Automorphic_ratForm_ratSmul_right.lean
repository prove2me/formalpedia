-- Prove2me | solution 1 for GroundTheory.Automorphic.ratForm_ratSmul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:22:40.579887+00:00
-- url     : https://prove2.me/submissions/596174ac-ba33-4ae3-bbd7-acf656e55f4f

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_e8.hex_0a.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_GramReduction
import Definitions.hex_25.hex_ff.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_IsIntegralVecCoordsOfRatCoordsSingle
import Theorems.hex_f1.hex_b1.Thm_GroundTheory_Automorphic_ratForm_smul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
variable (H : Matrix ι ι E)
variable {H}
omit [DecidableEq ι]
namespace GroundTheory.Automorphic
theorem _root_.solution (θ : K) (q : ℚ) (x y : ι → K ⊗[K] E) :
    ratForm H θ x ((q : K) • y) = q * ratForm H θ x y := by
  rw [ratForm_smul_right, mul_assoc, ← Rat.smul_def, map_smul, smul_eq_mul]
  rfl
end GroundTheory.Automorphic
