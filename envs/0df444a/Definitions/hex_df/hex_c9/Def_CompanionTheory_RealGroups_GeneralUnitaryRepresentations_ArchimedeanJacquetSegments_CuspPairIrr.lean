-- Prove2me | Definitions.hex_df.hex_c9.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_CuspPairIrr
-- name    : CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_CuspPairIrr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:45:28.095454+00:00
-- url     : https://prove2.me/theorems/dfc9babb-e797-5c21-a17e-eed9dfd538f6
-- title:
--   Cusp Pair Irr
-- statement:
--   Definitions and structural lemmas for Cusp Pair Irr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/CuspPairIrr.lean

import Definitions.hex_95.hex_a6.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_ComapTwKer
import Definitions.hex_a8.hex_6a.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_DerFin
import Definitions.hex_ce.hex_fe.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_JacquetModuleThetaTwist
import Definitions.hex_c6.hex_75.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_NontrivialOfIsIrreducible
import Definitions.hex_a1.hex_aa.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_CuspPair
import Mathlib
import Definitions.hex_aa.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeJacquetHoldsStatement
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


