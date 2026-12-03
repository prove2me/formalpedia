-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.An.zLC_dir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:57:52.786407+00:00
-- url     : https://prove2.me/submissions/fb8ffdc5-ab10-4965-be61-864e3baf5683

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.An
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} {TT : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx1.An
theorem _root_.solution (v w : M.Var r) : zLC w (dirE v) = dl v w := by
  unfold zLC dirE dl
  have hv' := (ofLex v).1.isLt
  have hw' := (ofLex w).1.isLt
  by_cases hw : ((ofLex w).1 : ℕ) < r <;> by_cases hv : ((ofLex v).1 : ℕ) < r
  · simp only [hw, hv, dif_pos, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply, Pi.single_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (congrArg Fin.val h1).symm h2
    · exact (h1 (Fin.ext h2.symm)).elim
    · rfl
  · simp only [hw, hv, dif_pos, dif_neg, not_false_eq_true, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply, Pi.zero_apply]
    rw [if_neg (by omega : ¬ (((ofLex v).1 : ℕ) = (ofLex w).1))]
  · simp only [hw, hv, dif_pos, dif_neg, not_false_eq_true, ContinuousLinearMap.coe_snd']
    rw [if_neg (by omega : ¬ (((ofLex v).1 : ℕ) = (ofLex w).1))]
  · simp only [hw, hv, dif_neg, not_false_eq_true, ContinuousLinearMap.coe_snd']
    rw [if_pos (by omega)]
end Formalism.FourierDecayAlt.P.MAx1.An
