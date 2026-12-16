-- Prove2me | Definitions.hex_0c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeAdjoint
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeAdjoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:18:22.931433+00:00
-- url     : https://prove2.me/theorems/0c462108-cee9-5c79-8168-6d38d098b207
-- title:
--   Base Change Adjoint
-- statement:
--   Definitions and structural lemmas for Base Change Adjoint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BaseChangeAdjoint.lean

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsExtendResidue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open scoped TensorProduct
open GlobalTheory.EigenSplit GlobalTheory.HTLat GlobalTheory.TotalFrame
namespace GlobalTheory.RedForm
end GlobalTheory.RedForm


