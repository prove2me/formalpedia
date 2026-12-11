-- Prove2me | Definitions.hex_79.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomAddEpsMul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomAddEpsMul
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-11T05:24:36.859069+00:00
-- url     : https://prove2.me/theorems/79390291-ee2d-59f8-8ffb-e0290d897a26
-- title:
--   Exists Ring Hom Add Eps Mul
-- statement:
--   Definitions and structural lemmas for Exists Ring Hom Add Eps Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRingHomAddEpsMul.lean

import Mathlib
import Definitions.hex_7e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransl
import Definitions.hex_24.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsChartPtChartPt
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
open GlobalTheory.CechKS
noncomputable section
open MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
namespace GlobalTheory.CechKS
end GlobalTheory.CechKS
end


