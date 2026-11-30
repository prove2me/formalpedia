-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.base_exponent_le_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:07:12.993279+00:00
-- url     : https://prove2.me/submissions/9d41cb87-d2ee-45a7-b014-904aa25c08ab

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial Finset
variable {s r p : ℕ} (S : SegData s) (aTop : Fin s → ℕ) (b : SegBlock s r)
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (hp : 1 ≤ p) (hE0 : 0 ≤ S.E0) : (S.A0 p : ℝ) ≤ S.a := by
  unfold SegData.A0
  refine (Int.floor_le _).trans ?_
  have hQ : (1 : ℝ) ≤ (S.Qj p : ℝ) := by
    unfold SegData.Qj
    exact_mod_cast Nat.one_le_pow _ _ hp
  rw [div_le_iff₀ (by linarith)]
  have ha : (0 : ℝ) ≤ S.a := Nat.cast_nonneg _
  nlinarith
end Formalism.MainNotions.G.CountingStatementReduction
