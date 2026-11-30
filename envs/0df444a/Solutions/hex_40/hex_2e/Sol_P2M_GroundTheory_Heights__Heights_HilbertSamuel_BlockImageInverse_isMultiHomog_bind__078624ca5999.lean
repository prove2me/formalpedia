-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_bind__078624ca5999
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:47:48.793636+00:00
-- url     : https://prove2.me/submissions/43c893a3-9bf5-482b-ba41-9ff3edc9e6cd

import Mathlib
import Definitions.hex_1f.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageInverse
import Definitions.hex_19.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageInverse
import Theorems.hex_ed.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_sum_9d9ecfb4d414
import Theorems.hex_dd.hex_35.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_prod_cd59385a6e80
import Theorems.hex_9a.hex_68.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_pow_86c21a7d20a0
import Theorems.hex_07.hex_40.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_C_mul_f2f78bee920c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageInverse
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageInverse
theorem _root_.solution {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
    {f : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) (τ : (Σ k, ι k) → MRing ι') (δ : K → K' → ℕ)
    (hτ : ∀ p, IsMultiHomog (τ p) (δ p.1)) : IsMultiHomog (bind₁ τ f) (∑ k, a k • δ k) := by
  rw [bind₁, aeval_def, eval₂_eq']
  refine isMultiHomog_sum _ fun m hm => ?_
  rw [MvPolynomial.algebraMap_eq]
  have hsum : ∑ k, a k • δ k = ∑ p : (Σ k, ι k), m p • δ p.1 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hf m hm k, Finset.sum_smul]
  rw [hsum]
  exact isMultiHomog_C_mul (isMultiHomog_prod _ fun p _ => isMultiHomog_pow (hτ p) _) _
end GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageInverse
