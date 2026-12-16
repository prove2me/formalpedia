-- Prove2me | Definitions.hex_eb.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConeFormOrder
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConeFormOrder
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:26:44.631181+00:00
-- url     : https://prove2.me/theorems/eb47651a-c908-5907-9a42-2434fc63b8a3
-- title:
--   Local Cone Form Order
-- statement:
--   Definitions and structural lemmas for Local Cone Form Order, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalConeFormOrder.lean

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_d7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelFormAlongDvr
import Definitions.hex_ea.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_RegVert
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeightOnePrimeEtaleStalkComapStatement
import Definitions.hex_dd.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompleteDvrOfLocalizationStatement
import Definitions.hex_5c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConeRegularPointStatement
import Definitions.hex_62.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalHeightOneLocalizationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
namespace GlobalTheory.DivDescent
end GlobalTheory.DivDescent


