-- Prove2me | Definitions.hex_1d.hex_9f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeFamilyOfGappedMultiplicity
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeFamilyOfGappedMultiplicity
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:29:20.429526+00:00
-- url     : https://prove2.me/theorems/1d9fb0d4-122b-5cd1-8e47-afe43a9bf2c9
-- title:
--   Theorem Three Family Of Gapped Multiplicity
-- statement:
--   Definitions and structural lemmas for Theorem Three Family Of Gapped Multiplicity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeFamilyOfGappedMultiplicity.lean

import Definitions.hex_64.hex_73.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HCFdegRGap
import Definitions.hex_f9.hex_b8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesExistence_LowKMultOneG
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
namespace Formalism.MainNotions.GappedMultiplicityBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.StandardLattice PI.UnitaryGroupMassFormula.HCFdegRGap
end Formalism.MainNotions.GappedMultiplicityBounds
end


