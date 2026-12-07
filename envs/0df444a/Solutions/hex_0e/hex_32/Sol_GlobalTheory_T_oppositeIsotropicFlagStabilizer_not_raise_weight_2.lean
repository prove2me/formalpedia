-- Prove2me | solution 2 for GlobalTheory.T.oppositeIsotropicFlagStabilizer_not_raise_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:41:50.468803+00:00
-- url     : https://prove2.me/submissions/6638bbb4-e892-4729-936e-7dc5b97e41f6

import Mathlib
import Definitions.hex_99.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OppositeIsotropicFlagStabilizerNotRaiseWeight
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_88.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OppositeIsotropicFlagStabilizerNotRaiseWeightStatement
import Theorems.hex_64.hex_09.Thm_GlobalTheory_UAut_OppFlagWeight_not_raise_of_mem_parFlag
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open scoped TensorProduct
open GlobalTheory.Mem.UnipCocompact
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E) (d : Fin r → ℕ) (M : ℕ), (∀ j, d j < M) → Formalism.UG.cT (σ : E →+* E) X * J * X = 0 → Formalism.UG.cT (σ : E →+* E) Y * J * Y = 0 → Formalism.UG.cT (σ : E →+* E) X * J * Y = 1 → ∀ p ∈ parFlag σ J Y d, ∀ a b, wt d M b < wt d M a → fam (adjA σ J) (idemA X (Formalism.UG.cT (σ : E →+* E) Y * J)) a * (matHom (AF F) σ J p).1 * fam (adjA σ J) (idemA X (Formalism.UG.cT (σ : E →+* E) Y * J)) b = 0 := by
  first | exact @GlobalTheory.UAut.OppFlagWeight.not_raise_of_mem_parFlag | exact GlobalTheory.UAut.OppFlagWeight.not_raise_of_mem_parFlag | (intros; apply GlobalTheory.UAut.OppFlagWeight.not_raise_of_mem_parFlag <;> assumption)
end _root_.GlobalTheory.T
