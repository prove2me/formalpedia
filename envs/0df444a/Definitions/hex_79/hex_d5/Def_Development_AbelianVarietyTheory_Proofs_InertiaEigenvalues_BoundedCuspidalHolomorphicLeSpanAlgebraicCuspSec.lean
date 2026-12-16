-- Prove2me | Definitions.hex_79.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundedCuspidalHolomorphicLeSpanAlgebraicCuspSec
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundedCuspidalHolomorphicLeSpanAlgebraicCuspSec
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:38:07.236716+00:00
-- url     : https://prove2.me/theorems/79d554fa-7e6a-5548-96ef-e6e41c9c20c1
-- title:
--   Bounded Cuspidal Holomorphic Le Span Algebraic Cusp Sec
-- statement:
--   Definitions and structural lemmas for Bounded Cuspidal Holomorphic Le Span Algebraic Cusp Sec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BoundedCuspidalHolomorphicLeSpanAlgebraicCuspSec.lean

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_f5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSectionFamilyNoCommonZeroLargeWeightStatement
import Definitions.hex_fd.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEvalAtNeZero
import Definitions.hex_a6.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HolomorphicSectionsSpanLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.Member GlobalTheory.CompRat GlobalTheory.FinalJoin
open scoped TensorProduct Matrix
namespace GlobalTheory.SmallWtSpan
end GlobalTheory.SmallWtSpan


