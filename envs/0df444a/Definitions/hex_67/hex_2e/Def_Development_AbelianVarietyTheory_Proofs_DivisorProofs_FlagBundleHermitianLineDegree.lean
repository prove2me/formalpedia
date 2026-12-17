-- Prove2me | Definitions.hex_67.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLineDegree
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLineDegree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:40:15.458484+00:00
-- url     : https://prove2.me/theorems/672e0c17-e200-52fc-bb1a-b573f32adc97
-- title:
--   Flag Bundle Hermitian Line Degree
-- statement:
--   Definitions and structural lemmas for Flag Bundle Hermitian Line Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleHermitianLineDegree.lean

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_14.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameStatement
import Definitions.hex_7a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestPointStatement
import Definitions.hex_d3.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolAVFibre
import Definitions.hex_60.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescOfPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.FlatModel GlobalTheory.AllWt
open Formalism.MainNotions.DIV.Cons (intO)
open scoped NNReal
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.HalfGeo
end GlobalTheory.HalfGeo


