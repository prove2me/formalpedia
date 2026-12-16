-- Prove2me | Definitions.hex_fc.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankSpanImageOfIsCompl
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankSpanImageOfIsCompl
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:17:24.886939+00:00
-- url     : https://prove2.me/theorems/fc81a6aa-ee38-577a-8cdc-8816a1617c71
-- title:
--   Finrank Span Image Of Is Compl
-- statement:
--   Definitions and structural lemmas for Finrank Span Image Of Is Compl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankSpanImageOfIsCompl.lean

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsExtendResidue
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_0c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DetCondTensorDefinite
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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
  ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory.EigenSplit GlobalTheory.HTLat GlobalTheory.TotalFrame GlobalTheory.FlagPts
open scoped TensorProduct
namespace GlobalTheory.RedRank
end GlobalTheory.RedRank


