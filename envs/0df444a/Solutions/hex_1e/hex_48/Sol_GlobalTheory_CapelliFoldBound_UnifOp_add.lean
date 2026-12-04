-- Prove2me | solution 1 for GlobalTheory.CapelliFoldBound.UnifOp.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:08:32.032809+00:00
-- url     : https://prove2.me/submissions/2135f2ea-f2cd-486d-b3b0-1346e0cbc97f

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_ad.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliWordProductDecayBoundUniform
import Theorems.hex_1f.hex_8c.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_CCle_add
import Theorems.hex_db.hex_b6.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_CkOn_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open GlobalTheory GlobalTheory.CapelliFoldBound
open Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.JCx2
variable {k r : ℕ} (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {Wp Wq}
namespace GlobalTheory.CapelliFoldBound
namespace UnifOp
theorem _root_.solution {o : ℕ} {Θ₁ Θ₂ : (Mat k r → (Wq →L[ℂ] Wp)) → Mat k r → (Wq →L[ℂ] Wp)}
    (h₁ : UnifOp Wp Wq o Θ₁) (h₂ : UnifOp Wp Wq o Θ₂) : UnifOp Wp Wq o (fun F g => Θ₁ F g + Θ₂ F g) := by
  obtain ⟨s1, K₁, hK₁, h1⟩ := h₁
  obtain ⟨s2, K₂, hK₂, h2⟩ := h₂
  refine ⟨fun F hF => Formalism.FourierDecayAlt.P.BetaSesquilinearity.CkOn_add (s1 F hF) (s2 F hF), K₁ + K₂, add_nonneg hK₁ hK₂,
    fun A m F b hF hF' => ?_⟩
  rw [add_mul]
  exact Formalism.FourierDecayAlt.P.BetaSesquilinearity.CCle_add (h1 A m F b hF hF') (h2 A m F b hF hF')
end UnifOp
end GlobalTheory.CapelliFoldBound
