-- Prove2me | Definitions.hex_7c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimePowerLatticeInclusionOfLocalModels
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimePowerLatticeInclusionOfLocalModels
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T06:18:05.299418+00:00
-- url     : https://prove2.me/theorems/7c2428fe-1da3-5551-a79d-8481014f970f
-- title:
--   Prime Power Lattice Inclusion Of Local Models
-- statement:
--   Definitions and structural lemmas for Prime Power Lattice Inclusion Of Local Models, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimePowerLatticeInclusionOfLocalModels.lean

import Mathlib
import Definitions.hex_36.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SumExpSt
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpoFrobIndep
import Definitions.hex_11.hex_cf.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkageAlt
import Definitions.hex_42.hex_86.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_WeightBounds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds
namespace GlobalTheory.ExpTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.ExpTie


