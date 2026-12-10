-- Prove2me | Definitions.hex_32.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentDerivationAffineChart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentDerivationAffineChart
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T16:22:30.510491+00:00
-- url     : https://prove2.me/theorems/3238d696-0da8-54de-9fcb-756a0e34a620
-- title:
--   Tangent Derivation Affine Chart
-- statement:
--   Definitions and structural lemmas for Tangent Derivation Affine Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentDerivationAffineChart.lean

import Mathlib
import Definitions.hex_7e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransl
import Definitions.hex_62.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerMatrixExists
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
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.KSPkg
open GlobalTheory.DeRham GlobalTheory.Cris
end GlobalTheory.KSPkg


