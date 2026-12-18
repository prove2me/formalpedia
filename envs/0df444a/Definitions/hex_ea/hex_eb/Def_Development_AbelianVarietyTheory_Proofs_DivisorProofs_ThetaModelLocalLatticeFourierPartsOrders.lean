-- Prove2me | Definitions.hex_ea.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaModelLocalLatticeFourierPartsOrders
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaModelLocalLatticeFourierPartsOrders
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T03:28:25.550489+00:00
-- url     : https://prove2.me/theorems/eaeb7709-7d5b-5930-8940-403775ce0aaa
-- title:
--   Theta Model Local Lattice Fourier Parts Orders
-- statement:
--   Definitions and structural lemmas for Theta Model Local Lattice Fourier Parts Orders, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaModelLocalLatticeFourierPartsOrders.lean

import Mathlib
import Definitions.hex_a1.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRankFormMinimalTuplesAtClosedPointStatement
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotOrdGeOfNotMem
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
namespace GlobalTheory.Poinc
end GlobalTheory.Poinc


