-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SmoothnessOrderArithmetic.ruleB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T01:47:19.044398+00:00
-- url     : https://prove2.me/submissions/ab051538-22b2-4d15-9ea5-efb2199b9088

import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_66.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivativeRulesA1
import Theorems.hex_c7.hex_09.Thm_Formalism_FourierDecayAlt_P_SmoothnessOrderArithmetic_ckOn_op_top
import Theorems.hex_c1.hex_74.Thm_Formalism_FourierDecayAlt_P_SmoothnessOrderArithmetic_dLR_R
import Theorems.hex_30.hex_28.Thm_Formalism_FourierDecayAlt_P_SmoothnessOrderArithmetic_dLR_L

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SmoothnessOrderArithmetic
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.B4 Formalism.FourierDecayAlt.P.Ux10
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.SmoothnessOrderArithmetic
theorem _root_.solution : C2.RuleB := by
  intro k r E _ _ A F hF X hX
  refine ⟨⟨ckOn_op_top false hF.1 hX.1, ?_⟩, ⟨ckOn_op_top true hF.1 hX.1, ?_⟩⟩
  · intro u v hu hv
    obtain ⟨C, hC⟩ := hF.2 u (v ++ [X]) hu (by
      intro Y hY; rcases List.mem_append.1 hY with h | h
      · exact hv Y h
      · rw [List.mem_singleton.1 h]; exact hX)
    refine ⟨C, fun g hg => ?_⟩
    have e : A - C2.B0 r - C2.B0 r * ((u.length : ℝ) + v.length) =
        A - C2.B0 r * ((u.length : ℝ) + (v ++ [X]).length) := by
      rw [List.length_append, List.length_singleton]; push_cast; ring
    have := hC g hg
    rw [← e, ← dLR_R] at this
    exact this
  · intro u v hu hv
    obtain ⟨C, hC⟩ := hF.2 (u ++ [X]) v (by
      intro Y hY; rcases List.mem_append.1 hY with h | h
      · exact hu Y h
      · rw [List.mem_singleton.1 h]; exact hX) hv
    refine ⟨C, fun g hg => ?_⟩
    have e : A - C2.B0 r - C2.B0 r * ((u.length : ℝ) + v.length) =
        A - C2.B0 r * (((u ++ [X]).length : ℝ) + v.length) := by
      rw [List.length_append, List.length_singleton]; push_cast; ring
    have := hC g hg
    rw [← e, ← dLR_L (fun Y hY => (hu Y hY).1) (fun Y hY => (hv Y hY).1) hX.1 hF.1 g hg] at this
    exact this
end Formalism.FourierDecayAlt.P.SmoothnessOrderArithmetic
