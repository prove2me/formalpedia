-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCx4.ma_op_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:14:43.135193+00:00
-- url     : https://prove2.me/submissions/a229922a-afa7-41d5-aeea-1622f3f24f94

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Theorems.hex_eb.hex_b0.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_CCle_smul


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
theorem _root_.solution {d o : ℕ} (a : ℂ) {Θ : (Mat k r → (Wq →L[ℂ] Wp)) → Mat k r → (Wq →L[ℂ] Wp)}
    (h : maOp Wp Wq d o Θ) : maOp Wp Wq d o (fun F g => a • Θ F g) := by
  refine ⟨fun A m => ?_, fun A m F F' c hF hF' g hg => ?_, fun A m F F' hF hF' hE g hg => ?_⟩
  · obtain ⟨K, hK0, hK⟩ := h.1 A m
    refine ⟨‖a‖ * K, mul_nonneg (norm_nonneg a) hK0, fun F b hF => ?_⟩
    rw [mul_assoc]
    exact CCle_smul a (hK F b hF)
  · show a • Θ (F + c • F') g = a • Θ F g + c • (a • Θ F' g)
    rw [h.2.1 A m F F' c hF hF' g hg, smul_add, smul_comm a c]
  · show a • Θ F g = a • Θ F' g
    rw [h.2.2 A m F F' hF hF' hE g hg]
end Formalism.FourierDecayAlt.P.JCx4
