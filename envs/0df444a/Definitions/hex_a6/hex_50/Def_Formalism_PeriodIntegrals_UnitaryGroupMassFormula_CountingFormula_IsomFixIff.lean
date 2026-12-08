-- Prove2me | Definitions.hex_a6.hex_50.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_IsomFixIff
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_IsomFixIff
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T01:00:16.572586+00:00
-- url     : https://prove2.me/theorems/a6509f53-bd9f-5c1b-bc3d-bbe721ade3a6
-- title:
--   Isom Fix Iff
-- statement:
--   Definitions and structural lemmas for Isom Fix Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/IsomFixIff.lean

import Mathlib
import Definitions.hex_ed.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OrthogonalLatticeMapExtension
import Definitions.hex_ac.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowsMassOf
import Definitions.hex_80.hex_4b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GluingMassHolds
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
open Formalism.HermitianLattices.Ext.L3
namespace GluedLatticeMass
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {V1 : Type} [AddCommGroup V1] [Module K V1] [Module (𝓞 K) V1] [IsScalarTower (𝓞 K) K V1]
end GluedLatticeMass
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW


