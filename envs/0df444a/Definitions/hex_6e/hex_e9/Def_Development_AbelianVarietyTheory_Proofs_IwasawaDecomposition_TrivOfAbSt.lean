-- Prove2me | Definitions.hex_6e.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrivOfAbSt
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrivOfAbSt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T12:02:24.670841+00:00
-- url     : https://prove2.me/theorems/6ee9c92b-c511-5760-bfb8-4e1e448e0b20
-- title:
--   Triv Of Ab St
-- statement:
--   Definitions and structural lemmas for Triv Of Ab St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrivOfAbSt.lean

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_a2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ArcWitMemRangeJKOfMemRangeJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.LocM.Cht
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.LocM.Cht
end GlobalTheory.LocM.Cht


