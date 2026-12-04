-- Prove2me | solution 1 for GlobalTheory.TypeSum.CoefClos.exists_adjoint_word
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:41:33.448958+00:00
-- url     : https://prove2.me/submissions/74862ac3-24d6-42f6-afab-4ea5bb35ff69

import Mathlib
import Definitions.hex_cc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotMemOfMulExp
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_61.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeRelationOfLocallyUniformLimit
import Theorems.hex_9a.hex_7f.Thm_GlobalTheory_TypeSum_CoefClos_exists_adjoint_ltr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped Topology ContDiff
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CoefClos
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.TypeSum.CoefClos
theorem _root_.solution (u : List (Ltr ε)) : ∀ {φ : Mx n → ℂ}, IsTest ε φ → ∃ ψ, IsTest ε ψ ∧ ∀ F, CSm ε F →
    ∫ g : UJ ε, φ (umat g) * wordF u F (umat g) ∂(muG ε) = ∫ g : UJ ε, ψ (umat g) * F (umat g) ∂(muG ε) := by
  induction u with
  | nil => exact fun hφ => ⟨_, hφ, fun _ _ => rfl⟩
  | cons x u ih =>
    intro φ hφ
    obtain ⟨ψ, h1, h2⟩ := exists_adjoint_ltr x hφ
    obtain ⟨χ, h3, h4⟩ := ih h1
    exact ⟨χ, h3, fun F hF => (h2 _ (hF.wordF u)).trans (h4 F hF)⟩
end GlobalTheory.TypeSum.CoefClos
