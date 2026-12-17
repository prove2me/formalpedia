-- Prove2me | Definitions.hex_a5.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTopPowLinearSum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTopPowLinearSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:56:34.140601+00:00
-- url     : https://prove2.me/theorems/a513ea9e-4793-5b60-ad30-ed2b0f8be56c
-- title:
--   Chern Top Pow Linear Sum
-- statement:
--   Definitions and structural lemmas for Chern Top Pow Linear Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernTopPowLinearSum.lean

import Mathlib
import Definitions.hex_fe.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedOfDivisors
import Definitions.hex_bd.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointTwo_890ee619b0804a3d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ChernWeilLine
open ReciprocityTheory.L2DbarEstimates (V)
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ChernWeilLine
end GlobalTheory.ChernWeilLine


