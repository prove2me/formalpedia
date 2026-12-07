-- Prove2me | Definitions.hex_47.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_JhMultRevJacSub
-- name    : Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_JhMultRevJacSub
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:26:18.883759+00:00
-- url     : https://prove2.me/theorems/47e4821c-f1e5-58c6-ac32-26d74a287633
-- title:
--   Jh Mult Rev Jac Sub
-- statement:
--   Definitions and structural lemmas for Jh Mult Rev Jac Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/SegmentJacquetSubquotients/JhMultRevJacSub.lean

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_HasFiniteLengthJacSub
import Definitions.hex_e1.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalPairSubGeneric
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_87.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WordOccursProductInterleave
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.Published GlobalTheory.SegmentRepModel Zc
open PositivityTheory.Pf1.SegRepC.SegTwo
namespace PositivityTheory.RgGu.SRC
namespace SrRev
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end SrRev
open SrRev
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end PositivityTheory.RgGu.SRC
end


