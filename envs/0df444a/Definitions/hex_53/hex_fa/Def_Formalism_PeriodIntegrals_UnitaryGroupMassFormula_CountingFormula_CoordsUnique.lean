-- Prove2me | Definitions.hex_53.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CoordsUnique
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CoordsUnique
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:05:43.609584+00:00
-- url     : https://prove2.me/theorems/53fa9ffd-2700-55c0-9c66-db7de2b98a09
-- title:
--   Coords Unique
-- statement:
--   Definitions and structural lemmas for Coords Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CoordsUnique.lean

import Mathlib
import Definitions.hex_68.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ExistsExactIdeal
import Definitions.hex_39.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LinearIndependentOfDetGram
import Definitions.hex_20.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowersNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt
noncomputable section
namespace PI.UnitaryGroupMassFormula.CntFormula.R6
section Coords
variable {K V ι : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [Fintype ι] [DecidableEq ι]
end Coords
end PI.UnitaryGroupMassFormula.CntFormula.R6


