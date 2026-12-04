-- Prove2me | solution 1 for GlobalTheory.TypeSum.SmoothFrechet.norm_le_sn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:18:13.336589+00:00
-- url     : https://prove2.me/submissions/d02960dd-bea5-445c-93a9-103faf055f69

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_58.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalLog
import Definitions.hex_02.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedDerivativeFamiliesModerateGrowthStatement
import Definitions.hex_ca.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsModerateGrowthSmoothFrechetRep
import Theorems.hex_b1.hex_ef.Thm_GlobalTheory_TypeSum_SmoothFrechet_sz_nonneg
import Theorems.hex_c8.hex_8b.Thm_GlobalTheory_TypeSum_SmoothFrechet_sn_der_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.SmoothFrechet
variable {n : ℕ} {ε : Fin n → Bool} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ρ : Mx n → (E →L[ℂ] E)}
variable {d : ℕ}
variable {b : Fin d → lie (Jm ε)} {φ : Fin d → (Mx n →ₗ[ℝ] ℝ)}
namespace GlobalTheory.TypeSum.SmoothFrechet
theorem _root_.solution (hb : ∀ X : lie (Jm ε), ∑ j, φ j X • b j = X) (l : List (lie (Jm ε))) :
    ∃ C, 0 ≤ C ∧ ∀ v : Fam ε ρ, ‖v.1 l‖ ≤ C * sn ρ b l.length v := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨1, zero_le_one, fun v => by rw [one_mul]; rfl⟩
  | append_singleton l X ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨C * sz φ X, mul_nonneg hC (sz_nonneg _ _), fun v => (h (der ρ X v)).trans ?_⟩
    rw [mul_assoc, List.length_append]
    exact mul_le_mul_of_nonneg_left (sn_der_le hb _ X v) hC
end GlobalTheory.TypeSum.SmoothFrechet
