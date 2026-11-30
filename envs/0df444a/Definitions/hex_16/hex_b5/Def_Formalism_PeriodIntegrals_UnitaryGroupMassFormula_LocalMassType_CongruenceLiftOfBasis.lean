-- Prove2me | Definitions.hex_16.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_CongruenceLiftOfBasis
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_CongruenceLiftOfBasis
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T12:44:00.110469+00:00
-- url     : https://prove2.me/theorems/16b560e9-fb04-5267-91a0-36b668dda6f0
-- title:
--   Congruence Lift Of Basis
-- statement:
--   Definitions and structural lemmas for Congruence Lift Of Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/CongruenceLiftOfBasis.lean

import Definitions.hex_46.hex_a4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WCoreG
import Definitions.hex_e9.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_MemSecondProjectionIff
import Definitions.hex_5f.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SaturatedSplitLattice
import Definitions.hex_61.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxStep
import Definitions.hex_2a.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IsClosedCongruenceSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.LocMassTypL
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
  PI.LocMassTypW
open scoped TensorProduct
section Core
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Core
end PI.LocMassTypL


