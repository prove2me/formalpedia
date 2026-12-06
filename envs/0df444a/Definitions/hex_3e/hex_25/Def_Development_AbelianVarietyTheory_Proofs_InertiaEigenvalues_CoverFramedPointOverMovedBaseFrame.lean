-- Prove2me | Definitions.hex_3e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverFramedPointOverMovedBaseFrame
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverFramedPointOverMovedBaseFrame
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:56:01.289657+00:00
-- url     : https://prove2.me/theorems/3e2528fe-83e9-5d0d-90c6-f4bfce1bd254
-- title:
--   Cover Framed Point Over Moved Base Frame
-- statement:
--   Definitions and structural lemmas for Cover Framed Point Over Moved Base Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoverFramedPointOverMovedBaseFrame.lean

import Mathlib
import Definitions.hex_53.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverReadingEqPowMulMovedFrameReading
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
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
namespace GlobalTheory.CoverFrameOver
open GlobalTheory.CoverFrameRead
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.CoverFrameOver


