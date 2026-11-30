-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.letG_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:11:49.186589+00:00
-- url     : https://prove2.me/submissions/d5c36882-2800-4beb-ba4a-3101370a6682

import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
import Theorems.hex_89.hex_8e.Thm_Formalism_MainNotions_LemmaBAlt_C_mem_sub
import Theorems.hex_1b.hex_51.Thm_Formalism_MainNotions_LemmaBAlt_X_mem_goodSub
import Theorems.hex_7c.hex_e0.Thm_Formalism_MainNotions_LemmaBAlt_sigMat_apply
import Theorems.hex_37.hex_74.Thm_Formalism_MainNotions_LemmaBAlt_sigMat_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable (p f : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF p f) O] {N k : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (LL : LiftLetters (Fin N)) (g : Matrix (Fin k) (Fin k) (WF p f)) (hg : IsGLW g) (i : Fin N)
    (b : Fin k) : letG p f (O := O) LL g i b ∈ intSub O (Fin N × Fin k) := by
  unfold letG
  split_ifs
  · refine Subalgebra.sum_mem _ fun a _ => Subalgebra.mul_mem _ (X_mem_goodSub _ rfl) ?_
    rw [sigMat_apply]; exact C_mem_sub _ _
  · refine Subalgebra.sum_mem _ fun a _ => Subalgebra.mul_mem _ (X_mem_goodSub _ rfl) ?_
    rw [sigMat_inv p f O g hg, sigMat_apply]; exact C_mem_sub _ _
end Formalism.MainNotions.LemmaBAlt
