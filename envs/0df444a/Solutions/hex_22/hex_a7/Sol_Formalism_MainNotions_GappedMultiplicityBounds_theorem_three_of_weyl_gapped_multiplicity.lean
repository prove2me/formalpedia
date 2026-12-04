-- Prove2me | solution 1 for Formalism.MainNotions.GappedMultiplicityBounds.theorem_three_of_weyl_gapped_multiplicity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:50:22.117512+00:00
-- url     : https://prove2.me/submissions/8d65d629-d668-4e6b-91d0-c7c1a7295038

import Definitions.hex_64.hex_73.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HCFdegRGap
import Definitions.hex_f9.hex_b8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesExistence_LowKMultOneG
import Definitions.hex_1d.hex_9f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeFamilyOfGappedMultiplicity
import Theorems.hex_96.hex_da.Thm_Formalism_MainNotions_GappedMultiplicityBounds_theorem_three_of_gap_bound
import Theorems.hex_5c.hex_3d.Thm_PI_UnitaryGroupMassFormula_HCFdegRGap_hCFdegRGap_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.MainNotions Formalism.MainNotions.GappedMultiplicityBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.StandardLattice PI.UnitaryGroupMassFormula.HCFdegRGap
namespace Formalism.MainNotions.GappedMultiplicityBounds
theorem _root_.solution (hW : DiscreteSeriesWeylDimension.WeylForK) (hL : DiscreteSeriesWeylDimension.LowKMultOneG) : Formalism.MainNotions.RT.DiscreteSeriesDegreeBoundsAllScales :=
  fun cd s hc => theorem_three_of_gap_bound s (PI.UnitaryGroupMassFormula.HCFdegRGap.hCFdegRGap_holds cd s hc) hW hL
end Formalism.MainNotions.GappedMultiplicityBounds
