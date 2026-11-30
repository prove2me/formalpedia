-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.intPol_le_bbSpec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:21:42.707965+00:00
-- url     : https://prove2.me/submissions/4820b919-bb14-43c1-b2c7-2b7433cfad1c

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_5d.hex_21.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_integral_poly_iff_coeff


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
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (hV : ValuationProperties p O) (σ : Type) (sp : ℕ) : IntPol O σ ≤ bbSpec O p σ sp := by
  intro F hF
  rw [mem_integral_poly_iff_coeff] at hF
  rw [F.as_sum]
  refine Submodule.sum_mem _ fun m _ => Submodule.subset_span ⟨m, F.coeff m, ?_, rfl⟩
  have h1 : (0 : WithTop ℚ) ≤ vK p (F.coeff m) := (hV.2.2.2.2.2 _).2 (hF m)
  have h2 : (0 : WithTop ℚ) ≤
      (((padicValNat p (expFact m) : ℚ) / 2 + (padicValNat p sp : ℚ) / 2 : ℚ) : WithTop ℚ) := by
    have : (0 : ℚ) ≤ (padicValNat p (expFact m) : ℚ) / 2 + (padicValNat p sp : ℚ) / 2 := by positivity
    exact_mod_cast this
  exact add_nonneg h1 h2
end Formalism.MainNotions.G.CountingStatementReduction
