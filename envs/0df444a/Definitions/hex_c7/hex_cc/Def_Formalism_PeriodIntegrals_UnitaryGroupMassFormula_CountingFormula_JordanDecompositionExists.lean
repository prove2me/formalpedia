-- Prove2me | Definitions.hex_c7.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_JordanDecompositionExists
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_JordanDecompositionExists
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:54:12.659791+00:00
-- url     : https://prove2.me/theorems/c7cc6994-6975-5954-abe4-11fa3125b17d
-- title:
--   Jordan Decomposition Exists
-- statement:
--   Definitions and structural lemmas for Jordan Decomposition Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/JordanDecompositionExists.lean

import Mathlib
import Definitions.hex_ed.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_NormMMOfJD
import Definitions.hex_04.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_JordanSplittingExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
namespace PI.UnitaryGroupMassFormula.CntFormula.R6
section Bridge
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι] [DecidableEq ι]
end Bridge
end PI.UnitaryGroupMassFormula.CntFormula.R6


