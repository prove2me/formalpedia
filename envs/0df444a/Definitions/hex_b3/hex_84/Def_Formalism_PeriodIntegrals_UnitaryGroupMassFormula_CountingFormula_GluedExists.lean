-- Prove2me | Definitions.hex_b3.hex_84.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GluedExists
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GluedExists
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T02:42:29.197747+00:00
-- url     : https://prove2.me/theorems/b3844824-43ef-5ea7-80c0-df0008b17353
-- title:
--   Glued Exists
-- statement:
--   Definitions and structural lemmas for Glued Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GluedExists.lean

import Mathlib
import Definitions.hex_90.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GluedLatticeMassFormula
import Definitions.hex_6a.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GlueExistsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open Classical
noncomputable section
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
open Formalism.HermitianLattices.Ext.L3 GluedLatticeMass OrbitSumPf
namespace GluedLatticeMass
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
variable {V1 : Type} [AddCommGroup V1] [Module K V1] [FiniteDimensional K V1] [Module (𝓞 K) V1]
  [IsScalarTower (𝓞 K) K V1]
end GluedLatticeMass
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW


