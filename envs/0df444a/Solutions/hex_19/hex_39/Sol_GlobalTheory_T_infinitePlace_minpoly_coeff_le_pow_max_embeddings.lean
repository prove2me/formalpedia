-- Prove2me | solution 1 for GlobalTheory.T.infinitePlace_minpoly_coeff_le_pow_max_embeddings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:23:50.340903+00:00
-- url     : https://prove2.me/submissions/e5e1f38c-4c74-4c02-a11a-819f9ef33d54

import Mathlib
import Definitions.hex_b0.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePlaceMinpolyCoeffLePowMaxEmbeddings
import Mathlib
import Definitions.hex_01.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneLeHtE
import Definitions.hex_31.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePlaceMinpolyCoeffLePowMaxEmbeddingsStatement
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_24.hex_76.Thm_GlobalTheory_minpoly_coeff_le_inf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (x : E) (w : InfinitePlace F) (j : ℕ), w ((minpoly F x).coeff j) ≤ 2 ^ Module.finrank F E * ((max 1 (Finset.univ.sup fun τ : EmbOver E w => ‖τ.1 x‖₊) : ℝ≥0) : ℝ) ^ Module.finrank F E := by
  first | exact @GlobalTheory.minpoly_coeff_le_inf | exact GlobalTheory.minpoly_coeff_le_inf | (intros; apply GlobalTheory.minpoly_coeff_le_inf <;> assumption)
end _root_.GlobalTheory.T
