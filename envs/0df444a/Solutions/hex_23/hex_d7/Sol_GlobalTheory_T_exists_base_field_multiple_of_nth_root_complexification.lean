-- Prove2me | solution 1 for GlobalTheory.T.exists_base_field_multiple_of_nth_root_complexification
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T18:42:48.804563+00:00
-- url     : https://prove2.me/submissions/e898cba6-a4fa-4264-b7ed-0273555f6369

import Mathlib
import Definitions.hex_f5.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBaseFieldMultipleOfNthRootComplexification
import Mathlib
import Definitions.hex_1f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KchMul
import Definitions.hex_67.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBaseFieldMultipleOfNthRootComplexificationStatement
import Theorems.hex_85.hex_67.Thm_GlobalTheory_KeyFourth_exists_eq_smul_pow_of_pow_eq_tmul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.ShFam GlobalTheory.LamT GlobalTheory.KeyFourth GlobalTheory.FrameUnif GlobalTheory.Reg
open scoped Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [Algebra K ℂ] (A : Type) [CommRing A] [Algebra K A] [IsDomain (ℂ ⊗[K] A)] (n : ℕ) (w : ℂ ⊗[K] A) (C : ℂ) (u : A), 0 < n → C ≠ 0 → u ≠ 0 → w ^ n = C ⊗ₜ[K] u → ∃ (a : K) (b : A), a ≠ 0 ∧ u = a • b ^ n := by
  first | exact @GlobalTheory.KeyFourth.exists_eq_smul_pow_of_pow_eq_tmul | exact GlobalTheory.KeyFourth.exists_eq_smul_pow_of_pow_eq_tmul | (intros; apply GlobalTheory.KeyFourth.exists_eq_smul_pow_of_pow_eq_tmul <;> assumption)
end _root_.GlobalTheory.T
