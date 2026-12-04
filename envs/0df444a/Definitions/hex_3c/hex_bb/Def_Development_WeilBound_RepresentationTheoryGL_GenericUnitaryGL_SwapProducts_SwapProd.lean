-- Prove2me | Definitions.hex_3c.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SwapProducts_SwapProd
-- name    : Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SwapProducts_SwapProd
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T18:47:37.218632+00:00
-- url     : https://prove2.me/theorems/3cbba685-c624-5fde-b5e7-534736299b9a
-- title:
--   Swap Prod
-- statement:
--   Definitions and structural lemmas for Swap Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/SwapProducts/SwapProd.lean

import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_9f.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReverseOrderedProductPermEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
namespace GlobalTheory.RgGu.Swap
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.RgGu.Swap


