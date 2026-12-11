-- Prove2me | Definitions.hex_5d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPtOfFlagAt
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPtOfFlagAt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T21:27:24.076226+00:00
-- url     : https://prove2.me/theorems/5d5fe71e-34db-52d5-b4d7-0cc65b49bac5
-- title:
--   Exists Pt Of Flag At
-- statement:
--   Definitions and structural lemmas for Exists Pt Of Flag At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPtOfFlagAt.lean

import Mathlib
import Definitions.hex_dc.hex_de.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoefSetNonemptyOfNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.LocM.FJ
open GlobalTheory.Toroidal
open GlobalTheory.ArcQ (Wit LieImg)
namespace GlobalTheory.LocM.FJ
end GlobalTheory.LocM.FJ


