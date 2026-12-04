-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCx4.ma_op_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:41:18.355765+00:00
-- url     : https://prove2.me/submissions/35677273-7de2-483e-b123-791465ac2b8a

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Theorems.hex_e4.hex_29.Thm_Formalism_FourierDecayAlt_P_JCx2_pd_ccle_mono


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
theorem _root_.solution {d d' o d'' : ℕ} (hd : d + d' ≤ d'') {c : Mat k r → ℂ} (hc : pdGood Wp Wq d c)
    {Θ : (Mat k r → (Wq →L[ℂ] Wp)) → Mat k r → (Wq →L[ℂ] Wp)} (h : maOp Wp Wq d' o Θ) :
    maOp Wp Wq d'' o (fun F g => c g • Θ F g) := by
  have hdr : (d : ℝ) + d' ≤ d'' := by exact_mod_cast hd
  have hin : ∀ (A : ℝ) (m : ℕ) (F : Mat k r → (Wq →L[ℂ] Wp)), InCC (A + d'') (m + o) F →
      InCC (A + d + d') (m + o) F := fun A m F ⟨b, hb⟩ => ⟨b, pd_ccle_mono (by linarith) le_rfl hb⟩
  refine ⟨fun A m => ?_, fun A m F F' a hF hF' g hg => ?_, fun A m F F' hF hF' hE g hg => ?_⟩
  · obtain ⟨Kc, hKc0, hKc⟩ := hc.2 A m
    obtain ⟨K, hK0, hK⟩ := h.1 (A + d) m
    refine ⟨Kc * K, mul_nonneg hKc0 hK0, fun F b hF => ?_⟩
    rw [mul_assoc]
    exact hKc _ _ (hK F b (pd_ccle_mono (by linarith) le_rfl hF))
  · show c g • Θ (F + a • F') g = c g • Θ F g + a • (c g • Θ F' g)
    rw [h.2.1 (A + d) m F F' a (hin A m F hF) (hin A m F' hF') g hg, smul_add, smul_comm (c g) a]
  · show c g • Θ F g = c g • Θ F' g
    rw [h.2.2 (A + d) m F F' (hin A m F hF) (hin A m F' hF') hE g hg]
end Formalism.FourierDecayAlt.P.JCx4
