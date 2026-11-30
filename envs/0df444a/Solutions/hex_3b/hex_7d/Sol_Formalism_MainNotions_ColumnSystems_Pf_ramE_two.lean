-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ramE_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:29:30.122203+00:00
-- url     : https://prove2.me/submissions/90b81488-7e32-4d2a-aba7-bbc65a7beb43

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {p : ℕ} {w : O} (hw : Irreducible w) (h2 : w ^ 2 = (p : O)) : ramE p O = 2 := by
  unfold ramE
  rw [← h2, IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hw]
  rfl
end Formalism.MainNotions.ColumnSystems.Pf
