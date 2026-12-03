-- Prove2me | solution 1 for Formalism.L2.G.Model.rho_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:28:36.465959+00:00
-- url     : https://prove2.me/submissions/3c17ff0d-1edc-471a-89b3-ec011a88a0f5

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_93.hex_5e.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_FinalT
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_6a.hex_d8.Def_Formalism_PeriodIntegrals_AdmissibleModel_WeylDim
import Theorems.hex_d4.hex_e0.Thm_Formalism_L2_G_Model_ext_cc
import Theorems.hex_73.hex_47.Thm_Formalism_L2_G_Model_ext_sum
import Theorems.hex_d4.hex_24.Thm_Formalism_L2_G_Model_ext_intl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.InvariantFactorPaths.GelfandTsetlinBases
namespace Formalism.L2.G.Model
theorem _root_.solution {k : ℕ} (μ : Fin (k + 1) → ℤ) (hμ : 0 ≤ μ (Fin.last k)) : Function.Surjective (rho μ) := by
  intro g
  refine ⟨⟨ext μ g.1, ext_intl μ hμ g, fun t => ext_sum μ hμ g t⟩, ?_⟩
  apply Subtype.ext
  funext a t
  exact ext_cc μ g.1 a t
end Formalism.L2.G.Model
