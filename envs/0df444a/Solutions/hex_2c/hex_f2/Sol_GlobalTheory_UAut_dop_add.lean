-- Prove2me | solution 1 for GlobalTheory.UAut.dop_add
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:46:30.656378+00:00
-- url     : https://prove2.me/submissions/0bcfdd1b-a461-407f-ac6d-7bca6f94801c

import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Theorems.hex_6e.hex_ba.Thm_GlobalTheory_UAut_foldr_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open scoped TensorProduct ContDiff
noncomputable section
open GlobalTheory GlobalTheory.UAut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
theorem solution {z : List (ℝ → GAd σ J) →₀ ℂ} (hz : ∀ l ∈ z.support, ∀ γ ∈ l, IsRealLine σ J γ)
    {f f' : GAd σ J → ℂ} (hf : IsSm σ J f) (hf' : IsSm σ J f') : dop z (f + f') = dop z f + dop z f' := by
  funext g
  simp only [dop, Finsupp.sum, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [foldr_add (hz l hl) hf hf', Pi.add_apply, mul_add]
