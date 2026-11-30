-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.uzgens_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:10:40.16676+00:00
-- url     : https://prove2.me/submissions/ee34d225-1836-4ac2-98f5-d271f1edcb00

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
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees MvPolynomial Finset
variable {K : Type} [Field K] {N r n : ℕ}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (Lt : Letters (Fin N)) (S : Set (Fin N)) (φ : Fin n → Fin r) (hφ : Function.Injective φ) :
    UZgens (subOps K Lt S φ) ⊆ UZgens (glOps K r Lt S) := by
  rintro u (⟨a, b, k, hab, rfl⟩ | ⟨a, k, rfl⟩)
  · exact Or.inl ⟨φ a, φ b, k, fun h => hab (hφ h), rfl⟩
  · exact Or.inr ⟨φ a, k, rfl⟩
end Formalism.MainNotions.G.CountingStatementReduction
