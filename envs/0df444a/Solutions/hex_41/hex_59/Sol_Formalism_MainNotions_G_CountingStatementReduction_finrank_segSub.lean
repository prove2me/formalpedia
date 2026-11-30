-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.finrank_segSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:00:31.292914+00:00
-- url     : https://prove2.me/submissions/2d841d34-57ba-421a-97ea-4eb68380e241

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_f5.hex_22.Thm_Formalism_MainNotions_G_CountingStatementReduction_rank_segSub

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
variable {s : ℕ} (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p r : ℕ) [NeZero r]
  (S : SegData s)
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (aTop : Fin s → ℕ)
    (L₂ : SegBlock s r → Submodule O (MvPolynomial (BVar (2 * s + 1) r S.t) (KK O)))
    (h : ∀ b ∈ keptSet p r S aTop, Module.rank O (L₂ b) < Cardinal.aleph0) :
    Module.finrank O (segSub O p r S aTop L₂) = ∑ b ∈ keptSet p r S aTop, Module.finrank O (L₂ b) := by
  unfold Module.finrank
  rw [rank_segSub]
  have h1 : ∑ b ∈ keptSet p r S aTop, Module.rank O (L₂ b) =
      ((∑ b ∈ keptSet p r S aTop, Cardinal.toNat (Module.rank O (L₂ b)) : ℕ) : Cardinal) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun b hb => (Cardinal.cast_toNat_of_lt_aleph0 (h b hb)).symm
  rw [h1, Cardinal.toNat_natCast]
end Formalism.MainNotions.G.CountingStatementReduction
