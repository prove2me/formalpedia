-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_extEv_le_one_924b09300bc2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:03:19.642933+00:00
-- url     : https://prove2.me/submissions/ed07214f-9435-4b12-92f7-8369a0cbe6d2

import Mathlib
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
import Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
import Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Theorems.hex_81.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_s_apply_0a14c710fa14
import Theorems.hex_9e.hex_39.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_rSq_nonneg_c4d46a3fabf2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
variable {D : ℕ} {U : Type} [TopologicalSpace U]
variable {X : EmbDatum D}
namespace GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
theorem _root_.solution (Z : ZeroDatum X) (k : Fin X.A.n) (y : X.U) : extEv Z k y ≤ 1 := by
  set E := ∑ l, ‖X.e l k y‖ ^ 2 with hE
  have hs : ∀ i, ‖Z.s i k y‖ ^ 2 ≤ (∑ l, ‖Z.c i l‖ ^ 2) * E := by
    intro i
    rw [s_apply]
    have h1 : ‖∑ l, Z.c i l * X.e l k y‖ ≤ ∑ l, ‖Z.c i l‖ * ‖X.e l k y‖ :=
      (norm_sum_le _ _).trans (le_of_eq (by simp))
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => ‖Z.c i l‖)
      (fun l => ‖X.e l k y‖)
    calc ‖∑ l, Z.c i l * X.e l k y‖ ^ 2 ≤ (∑ l, ‖Z.c i l‖ * ‖X.e l k y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
  have hsum : ∑ i, ‖Z.s i k y‖ ^ 2 ≤ rSq Z.c * E := by
    unfold rSq
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hs i
  have hE0 : 0 ≤ E := by positivity
  have hR0 := rSq_nonneg Z.c
  unfold extEv fsWeight
  rw [← hE]
  rcases hE0.lt_or_eq with hEpos | hE0'
  · rw [Real.exp_neg, Real.exp_log hEpos]
    rcases hR0.lt_or_eq with hRpos | hR0'
    · rw [div_le_one hRpos]
      calc (∑ i, ‖Z.s i k y‖ ^ 2) * E⁻¹ ≤ (rSq Z.c * E) * E⁻¹ :=
            mul_le_mul_of_nonneg_right hsum (inv_nonneg.2 hE0)
        _ = rSq Z.c := by field_simp
    · rw [← hR0']; simp
  · have : ∑ i, ‖Z.s i k y‖ ^ 2 = 0 :=
      le_antisymm (by simpa [← hE0'] using hsum) (by positivity)
    rw [this]; simp
end GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
