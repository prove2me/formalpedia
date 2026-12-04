-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCx4.ma_inCC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:14:47.190275+00:00
-- url     : https://prove2.me/submissions/7aa5c8af-6541-46f4-a947-c14e0cebfbab

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx4
open Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.P.JCx2
variable {k r : ℕ} (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {Wp Wq}
namespace Formalism.FourierDecayAlt.P.JCx4
theorem _root_.solution {d o : ℕ} {Θ : (Mat k r → (Wq →L[ℂ] Wp)) → Mat k r → (Wq →L[ℂ] Wp)}
    (h : maOp Wp Wq d o Θ) {A : ℝ} {m : ℕ} {F : Mat k r → (Wq →L[ℂ] Wp)} (hF : InCC (A + d) (m + o) F) :
    InCC A m (Θ F) := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨K, -, hK⟩ := h.1 A m
  exact ⟨K * c, hK F c hc⟩
end Formalism.FourierDecayAlt.P.JCx4
