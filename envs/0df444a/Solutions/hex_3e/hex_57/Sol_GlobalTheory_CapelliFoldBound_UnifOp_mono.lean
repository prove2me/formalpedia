-- Prove2me | solution 1 for GlobalTheory.CapelliFoldBound.UnifOp.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:38:19.813188+00:00
-- url     : https://prove2.me/submissions/6dc72c1e-acbb-4fe4-a4fd-0b5df2a1e3b7

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_ad.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliWordProductDecayBoundUniform
import Theorems.hex_e4.hex_29.Thm_Formalism_FourierDecayAlt_P_JCx2_pd_ccle_mono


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
theorem _root_.solution {o o' : ℕ} (ho : o ≤ o')
    {Θ : (Mat k r → (Wq →L[ℂ] Wp)) → Mat k r → (Wq →L[ℂ] Wp)} (h : UnifOp Wp Wq o Θ) : UnifOp Wp Wq o' Θ := by
  obtain ⟨h1, K, hK, h2⟩ := h
  exact ⟨h1, K, hK, fun A m F b hF hF' => h2 A m F b hF (pd_ccle_mono le_rfl (by omega) hF')⟩
end UnifOp
end GlobalTheory.CapelliFoldBound
