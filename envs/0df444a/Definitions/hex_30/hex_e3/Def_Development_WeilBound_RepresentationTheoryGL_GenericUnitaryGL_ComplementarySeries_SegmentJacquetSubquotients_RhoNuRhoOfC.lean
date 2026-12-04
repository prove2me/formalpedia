-- Prove2me | Definitions.hex_30.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_RhoNuRhoOfC
-- name    : Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_RhoNuRhoOfC
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T19:11:46.450508+00:00
-- url     : https://prove2.me/theorems/30e348e1-928d-55de-856f-ee4dbd1b46f9
-- title:
--   Rho Nu Rho Of C
-- statement:
--   Definitions and structural lemmas for Rho Nu Rho Of C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/SegmentJacquetSubquotients/RhoNuRhoOfC.lean

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_6b.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_HasFiniteLengthJacSub
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.Published
namespace PositivityTheory.RgGu.NR
namespace RedC
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end RedC
end PositivityTheory.RgGu.NR


