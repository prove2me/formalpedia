-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.q_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:35:19.711634+00:00
-- url     : https://prove2.me/submissions/e49c3228-5a36-47f8-a73a-503f0f0640a2

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_7d.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PairTermsOfFlagRigidity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (large₂ : SizeData₂ D)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {M mx CN CE CG a1 a2 a3 f3 : ℝ} (hM : 32 ≤ M) (hCN : CN ≤ mx) (hCE : CE ≤ mx) (hmx : 0 ≤ mx)
    (hCG : mx + 1 ≤ CG) (h1 : a1 ≤ 1) (_h2 : 0 ≤ a2) (h2' : a2 ≤ 1) (h3' : 0 ≤ a3) (h3 : a3 ≤ 1) (_hf : 0 ≤ f3) (hf' : f3 ≤ 2) :
    2 * (a1 + a2 * Real.exp (CN * M)) + 2 * (f3 * (a3 + Real.exp (CE * M))) ≤ Real.exp (CG * M) := by
  have hM0 : 0 ≤ M := by linarith
  have hE1 : 1 ≤ Real.exp (mx * M) := Real.one_le_exp (mul_nonneg hmx hM0)
  have hN : Real.exp (CN * M) ≤ Real.exp (mx * M) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCN hM0)
  have hEE : Real.exp (CE * M) ≤ Real.exp (mx * M) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCE hM0)
  have hG : Real.exp (mx * M) * Real.exp M ≤ Real.exp (CG * M) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hexpM : 33 ≤ Real.exp M := by
    have := Real.add_one_le_exp M
    linarith
  have hpN := Real.exp_pos (CN * M)
  have hpE := Real.exp_pos (CE * M)
  have h1' : a2 * Real.exp (CN * M) ≤ Real.exp (mx * M) := by nlinarith
  have hs0 : 0 ≤ a3 + Real.exp (CE * M) := by linarith
  have h2' : f3 * (a3 + Real.exp (CE * M)) ≤ 2 * (1 + Real.exp (mx * M)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hf') hs0]
  have h33 : 33 * Real.exp (mx * M) ≤ Real.exp (mx * M) * Real.exp M := by nlinarith
  linarith
end Formalism.MainNotions.BridgeLemma
