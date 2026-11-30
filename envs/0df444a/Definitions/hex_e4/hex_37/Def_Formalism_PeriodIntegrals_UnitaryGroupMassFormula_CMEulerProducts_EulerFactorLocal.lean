-- Prove2me | Definitions.hex_e4.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMEulerProducts_EulerFactorLocal
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMEulerProducts_EulerFactorLocal
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T00:16:16.808001+00:00
-- url     : https://prove2.me/theorems/e437077a-fd95-4366-bb62-47739d83b579
-- title:
--   Euler Factor Local
-- statement:
--   Definitions and structural lemmas for Euler Factor Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CMEulerProducts/EulerFactorLocal.lean

import Mathlib
import Definitions.hex_c1.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMEulerProducts_StepRegroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
namespace CMEul
open Formalism.L2.SG.MassRatio Formalism.HermitianLatticesTheory
end CMEul


