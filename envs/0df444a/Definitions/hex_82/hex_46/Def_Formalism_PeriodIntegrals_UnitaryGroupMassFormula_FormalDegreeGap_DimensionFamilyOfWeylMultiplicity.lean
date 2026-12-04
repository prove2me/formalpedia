-- Prove2me | Definitions.hex_82.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_DimensionFamilyOfWeylMultiplicity
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_DimensionFamilyOfWeylMultiplicity
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:12:18.653309+00:00
-- url     : https://prove2.me/theorems/82469c9e-3649-57a1-88e3-53b821c4bf59
-- title:
--   Dimension Family Of Weyl Multiplicity
-- statement:
--   Definitions and structural lemmas for Dimension Family Of Weyl Multiplicity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FormalDegreeGap/DimensionFamilyOfWeylMultiplicity.lean

import Definitions.hex_7d.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_HCFdegRGapHolds
import Definitions.hex_84.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_DimensionBoundOfGapUniform
import Definitions.hex_d7.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PartFiveExplicitOfPropositions
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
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
namespace PI.UnitaryGroupMassFormula.HCFdegRGap
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.StandardLattice
end PI.UnitaryGroupMassFormula.HCFdegRGap


