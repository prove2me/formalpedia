-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.Gram.fibreOrbit_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:27:02.875645+00:00
-- url     : https://prove2.me/submissions/64993a9b-c510-4534-b601-68f51d2e4302

import Definitions.hex_9b.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_GfEqOfZhat
import Definitions.hex_08.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFlWitt
import Definitions.hex_09.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FibreOrbits_FibreOrbitOf
import Definitions.hex_1f.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FixedFrameProperty
import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_4a.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FixedPointsGramVector
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_0a.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PGsWitt
import Theorems.hex_2d.hex_ce.Thm_Formalism_FourierDecayAlt_P_fixed_frame_property
import Theorems.hex_34.hex_1d.Thm_Formalism_FourierDecayAlt_P_gram_block_form
import Theorems.hex_0a.hex_5e.Thm_P2M_Formalism_FourierDecayAlt_P_gram_independent_signature__beaecb61dd07
import Theorems.hex_df.hex_a7.Thm_PI_UnitaryGroupMassFormula_DLm_Lifts_wittHpk
import Theorems.hex_1f.hex_98.Thm_PI_UnitaryGroupMassFormula_FibOrbAsmW_fibreOrbit_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm PI.UnitaryGroupMassFormula.DLm.Gram
namespace PI.UnitaryGroupMassFormula.DLm.Gram
theorem _root_.solution : C2.FibreOrbit :=
  PI.UnitaryGroupMassFormula.FibOrbAsmW.fibreOrbit_of (fun k r _ _ x y hx hy hg => PI.UnitaryGroupMassFormula.DLm.Lifts.wittHpk k r x y hx hy hg)
    Formalism.FourierDecayAlt.P.fixed_frame_property Formalism.FourierDecayAlt.P.gram_block_form Formalism.FourierDecayAlt.P.gram_independent_signature'
end PI.UnitaryGroupMassFormula.DLm.Gram
