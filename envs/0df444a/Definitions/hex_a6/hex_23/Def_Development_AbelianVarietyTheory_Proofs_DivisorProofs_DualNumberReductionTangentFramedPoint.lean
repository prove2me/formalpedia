-- Prove2me | Definitions.hex_a6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberReductionTangentFramedPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberReductionTangentFramedPoint
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T16:24:23.640124+00:00
-- url     : https://prove2.me/theorems/a62334d8-0342-50b7-8ff7-ce8485195e14
-- title:
--   Dual Number Reduction Tangent Framed Point
-- statement:
--   Definitions and structural lemmas for Dual Number Reduction Tangent Framed Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberReductionTangentFramedPoint.lean

import Definitions.hex_7e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransl
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LogPole
open scoped Classical
namespace GlobalTheory.EpsRedFr
end GlobalTheory.EpsRedFr


