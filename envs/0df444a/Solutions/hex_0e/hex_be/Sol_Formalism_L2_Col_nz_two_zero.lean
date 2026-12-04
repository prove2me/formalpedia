-- Prove2me | solution 1 for Formalism.L2.Col.nz_two_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:06:02.781584+00:00
-- url     : https://prove2.me/submissions/1549ba7c-d84a-46e1-9a07-82e8013bf8e0

import Mathlib
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
import Theorems.hex_a6.hex_aa.Thm_Formalism_L2_Col_nz_sum_normSq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col
theorem _root_.solution (hconj : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = starRingEnd ℂ (φ x)) {ι : Type} [Fintype ι]
    (x : ι → 𝓞 E) (h : ∑ i, star ((x i : 𝓞 E) : E) * ((x i : 𝓞 E) : E) = 1) {a b : ι} (hab : a ≠ b)
    (ha : x a ≠ 0) : x b = 0 := by
  classical
  by_contra hb
  have hy : x a * x b ≠ 0 := mul_ne_zero ha hb
  have key : ∀ v : InfinitePlace E, v (((x a * x b : 𝓞 E)) : E) < 1 := by
    intro v
    have h1 := nz_sum_normSq hconj x h v.embedding
    have h2 : Complex.normSq (v.embedding ((x a : 𝓞 E) : E)) + Complex.normSq (v.embedding ((x b : 𝓞 E) : E)) ≤ 1 := by
      rw [← h1, ← Finset.sum_pair (f := fun i => Complex.normSq (v.embedding ((x i : 𝓞 E) : E))) hab]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => Complex.normSq_nonneg _
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, InfinitePlace.norm_embedding_eq,
      InfinitePlace.norm_embedding_eq] at h2
    have h3 : v (((x a * x b : 𝓞 E)) : E) = v ((x a : 𝓞 E) : E) * v ((x b : 𝓞 E) : E) := by
      rw [show (((x a * x b : 𝓞 E)) : E) = ((x a : 𝓞 E) : E) * ((x b : 𝓞 E) : E) from
        map_mul (algebraMap (𝓞 E) E) _ _, map_mul]
    rw [h3]
    nlinarith [sq_nonneg (v ((x a : 𝓞 E) : E) - v ((x b : 𝓞 E) : E))]
  obtain ⟨v0⟩ : Nonempty (InfinitePlace E) := inferInstance
  have := InfinitePlace.one_le_of_lt_one (w := v0) hy fun z _ => key z
  exact absurd (key v0) (not_lt.mpr this)
end Formalism.L2.Col
