-- Prove2me | solution 1 for CrystallineSemistableComparison.fc_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:31:57.947781+00:00
-- url     : https://prove2.me/submissions/dc7118c5-a12b-478b-a71d-4151ddf906af

import Mathlib
import Definitions.hex_aa.hex_a9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_StmtPhi
import Definitions.hex_f5.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_CrBase
import Definitions.hex_47.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_Imports
import Definitions.hex_aa.hex_83.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TiltSectionUnits_FcIsUnitSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime]
namespace CrystallineSemistableComparison
theorem _root_.solution {R F : Type*} [CommRing R] [Field F] (f : R →+* F) {u : R} (hu : IsUnit u) :
    (f u)⁻¹ ∈ f.range := by
  obtain ⟨v, rfl⟩ := hu
  exact ⟨↑v⁻¹, map_units_inv (f : R →* F) v⟩
end CrystallineSemistableComparison
