-- Prove2me | solution 1 for GlobalTheory.MomCrit.eq_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:22:36.010327+00:00
-- url     : https://prove2.me/submissions/3d34667b-bf92-491a-95c5-14f36e8bb9b4

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_eb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMeasureOfBoundedMoments
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerCoefficientNormLeOneIffJetsBoundedMeasureM
import Theorems.hex_96.hex_41.Thm_GlobalTheory_MomCrit_evalFn_add
import Theorems.hex_a9.hex_21.Thm_GlobalTheory_MomCrit_evalFn_zero
import Theorems.hex_d8.hex_9c.Thm_GlobalTheory_MomCrit_evalFn_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate ContDiff
noncomputable section
open GlobalTheory GlobalTheory.MomCrit
variable {q : ℕ} [Fact q.Prime] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.MomCrit
theorem _root_.solution (ι : ℂ ≃+* ℂ_[q]) {κ : Type} [Fintype κ] {v : κ → V} {G : V → ℂ}
    (μ : C(κ → ℤ_[q], ℂ_[q]) →L[ℂ_[q]] ℂ_[q]) (h : ∀ n, μ (evalFn ι (Bp n)) = ι (jetL v G (Bp n)))
    (P : MvPolynomial κ ℂ) (hP : P ∈ Submodule.span ℂ (Set.range (Bp (κ := κ)))) :
    μ (evalFn ι P) = ι (jetL v G P) := by
  induction hP using Submodule.span_induction with
  | mem x hx => obtain ⟨n, rfl⟩ := hx; exact h n
  | zero => simp [evalFn_zero]
  | add x y _ _ hx hy => rw [evalFn_add, map_add, hx, hy, map_add, map_add]
  | smul c x _ hx => rw [evalFn_smul, map_smul, hx, map_smul, smul_eq_mul, smul_eq_mul, map_mul]
end GlobalTheory.MomCrit
