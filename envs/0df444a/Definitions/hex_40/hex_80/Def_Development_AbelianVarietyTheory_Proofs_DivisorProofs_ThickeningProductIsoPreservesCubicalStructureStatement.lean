-- Prove2me | Definitions.hex_40.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickeningProductIsoPreservesCubicalStructureStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickeningProductIsoPreservesCubicalStructureStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:43:11.201487+00:00
-- url     : https://prove2.me/theorems/4080cc54-3353-5f16-846e-0508edd6dfdb
-- title:
--   Thickening Product Iso Preserves Cubical Structure Statement
-- statement:
--   Definitions and structural lemmas for Thickening Product Iso Preserves Cubical Structure Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThickeningProductIsoPreservesCubicalStructureStatement.lean

import Mathlib
import Definitions.hex_21.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickeningProductIsoPreservesCubicalStructure
import Definitions.hex_6a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBoxGenOfSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam GlobalTheory.MumProd GlobalTheory.ProdUnif


