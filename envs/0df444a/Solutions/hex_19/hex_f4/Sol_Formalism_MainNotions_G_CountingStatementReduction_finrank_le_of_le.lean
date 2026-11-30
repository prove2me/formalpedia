-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.finrank_le_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:08:17.883624+00:00
-- url     : https://prove2.me/submissions/6b12e4ab-7b31-42bf-816d-22e656214a8d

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
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} {V : Type*}
  [AddCommGroup V] [Module O V] {be : V → V → KK O} {L L₁ : Submodule O V} {D D' κ : ℝ}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (h : L₁ ≤ L) (h0 : Module.finrank O L ≠ 0) :
    Module.finrank O L₁ ≤ Module.finrank O L := by
  have h1 : Module.rank O L₁ ≤ Module.rank O L := Submodule.rank_mono h
  have h2 : Module.rank O L < Cardinal.aleph0 := by
    by_contra hc
    exact h0 (Cardinal.toNat_apply_of_aleph0_le (not_lt.mp hc))
  exact Cardinal.toNat_le_toNat h1 h2
end Formalism.MainNotions.G.CountingStatementReduction
