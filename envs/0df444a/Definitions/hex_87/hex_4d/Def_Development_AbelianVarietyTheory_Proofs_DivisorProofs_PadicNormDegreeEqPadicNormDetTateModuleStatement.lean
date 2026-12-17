-- Prove2me | Definitions.hex_87.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicNormDegreeEqPadicNormDetTateModuleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicNormDegreeEqPadicNormDetTateModuleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T13:04:42.12087+00:00
-- url     : https://prove2.me/theorems/874d366e-2e66-5a37-bdc1-020d5a4a7b72
-- title:
--   Padic Norm Degree Eq Padic Norm Det Tate Module Statement
-- statement:
--   Definitions and structural lemmas for Padic Norm Degree Eq Padic Norm Det Tate Module Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicNormDegreeEqPadicNormDetTateModuleStatement.lean

import Mathlib
import Definitions.hex_dc.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicNormDegreeEqPadicNormDetTateModule
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory


