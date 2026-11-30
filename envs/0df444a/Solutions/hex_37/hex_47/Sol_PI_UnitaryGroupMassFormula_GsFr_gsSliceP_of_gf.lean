-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.gsSliceP_of_gf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:47:57.715055+00:00
-- url     : https://prove2.me/submissions/d9a2f746-332c-456c-adc4-bbc36992cb54

import Definitions.hex_2c.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_GsFrCut
import Definitions.hex_68.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_IsotropicSubspaceEqPrimed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution (hB : GfBase) (hS : GfSat) (hT : GfStab) (hL : GfLocal) : GsSliceP := by
  intro k r z z' hk hr hz hz'
  obtain ⟨D0⟩ := hB k r z z' hk hr hz hz'
  exact ⟨gfSig D0, hS k r z z' hk hr hz hz' D0, hT k r z z' hk hr hz hz' D0, hL k r z z' hk hr hz hz' D0⟩
end PI.UnitaryGroupMassFormula.GsFr
