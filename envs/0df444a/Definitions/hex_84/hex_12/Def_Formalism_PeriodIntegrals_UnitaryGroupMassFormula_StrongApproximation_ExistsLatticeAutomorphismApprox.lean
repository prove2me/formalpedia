-- Prove2me | Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_ExistsLatticeAutomorphismApprox
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_ExistsLatticeAutomorphismApprox
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:39:11.28913+00:00
-- url     : https://prove2.me/theorems/84122e9f-d72e-45a7-b3a0-63a9c9035c73
-- title:
--   Exists Lattice Automorphism Approx
-- statement:
--   Definitions and structural lemmas for Exists Lattice Automorphism Approx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StrongApproximation/ExistsLatticeAutomorphismApprox.lean

import Mathlib
import Definitions.hex_e2.hex_2d.Def_Formalism_PeriodIntegrals_StrongApproxE
import Definitions.hex_f5.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_LocSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
namespace PI.StrongApproxE
open Formalism.MainNotions.S.Loc
end PI.StrongApproxE


