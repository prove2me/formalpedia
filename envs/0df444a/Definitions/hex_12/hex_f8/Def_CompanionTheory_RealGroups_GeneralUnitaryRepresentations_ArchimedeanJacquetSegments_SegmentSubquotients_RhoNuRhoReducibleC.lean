-- Prove2me | Definitions.hex_12.hex_f8.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_RhoNuRhoReducibleC
-- name    : CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_RhoNuRhoReducibleC
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T02:03:31.889433+00:00
-- url     : https://prove2.me/theorems/12f8e30d-2adf-5ce1-9fca-40af05043668
-- title:
--   Rho Nu Rho Reducible C
-- statement:
--   Definitions and structural lemmas for Rho Nu Rho Reducible C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/SegmentSubquotients/RhoNuRhoReducibleC.lean

import Definitions.hex_df.hex_c9.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_CuspPairIrr
import Definitions.hex_2a.hex_3f.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_PosMkIff
import Definitions.hex_ff.hex_ad.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_ComplementaryOf
import Definitions.hex_a2.hex_20.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Compact
import Definitions.hex_b5.hex_d0.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_BoundB
import Definitions.hex_2e.hex_1f.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_ConjProd
import Definitions.hex_9a.hex_49.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_ConjDual
import Definitions.hex_69.hex_c6.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_ThetaContra
import Definitions.hex_68.hex_d4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_PiTensorTwist
import Definitions.hex_e7.hex_44.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SomeRed
import Definitions.hex_dc.hex_79.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_RhoNuRhoOfC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace CompanionTheory.RgGu.NR
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end CompanionTheory.RgGu.NR


