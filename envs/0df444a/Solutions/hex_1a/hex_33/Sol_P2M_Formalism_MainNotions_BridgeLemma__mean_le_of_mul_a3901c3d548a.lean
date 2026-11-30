-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__mean_le_of_mul_a3901c3d548a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:04:24.076372+00:00
-- url     : https://prove2.me/submissions/83988ecc-c76c-4acf-a196-140d9ab13a5b

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (what₂ : Finset (LatV D)) (N N' : LatV D → ℕ∞)
    {B K B2 : ℝ} (hB : 0 ≤ B) (h : MeanLe D F0 what₂ N' B)
    (hN : ∀ Λ ∈ what₂, (N Λ : ℝ≥0∞) ≤ (N' Λ : ℝ≥0∞) * ENNReal.ofReal K) (hle : B * K ≤ B2) :
    MeanLe D F0 what₂ N B2 := by
  unfold MeanLe at h ⊢
  calc ∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ) * (N Λ : ℝ≥0∞)
      ≤ ∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ) * (N' Λ : ℝ≥0∞) * ENNReal.ofReal K := by
        refine Finset.sum_le_sum fun Λ hΛ => ?_
        rw [mul_assoc]
        exact mul_le_mul_right (hN Λ hΛ) _
    _ = (∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ) * (N' Λ : ℝ≥0∞)) * ENNReal.ofReal K := by
        rw [Finset.sum_mul]
    _ ≤ (∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ)) * ENNReal.ofReal B * ENNReal.ofReal K := by
        exact mul_le_mul_left h _
    _ = (∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ)) * ENNReal.ofReal (B * K) := by
        rw [mul_assoc, ← ENNReal.ofReal_mul hB]
    _ ≤ _ := by
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hle) _
end Formalism.MainNotions.BridgeLemma₂
