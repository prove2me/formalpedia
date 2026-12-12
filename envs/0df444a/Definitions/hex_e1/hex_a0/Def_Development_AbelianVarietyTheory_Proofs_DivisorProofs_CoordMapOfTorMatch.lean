-- Prove2me | Definitions.hex_e1.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMapOfTorMatch
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMapOfTorMatch
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:34:24.5285+00:00
-- url     : https://prove2.me/theorems/e1a01eac-424a-5cff-af67-a20ee0a187e5
-- title:
--   Coord Map Of Tor Match
-- statement:
--   Definitions and structural lemmas for Coord Map Of Tor Match, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordMapOfTorMatch.lean

import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotOrdGeOfNotMem
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_40.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharactersRestrictLinearToTraitUniformisation
import Definitions.hex_d1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInertiaMovesTameRoot
import Definitions.hex_88.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOrdSub
import Definitions.hex_35.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TauCoordMulSq
import Definitions.hex_5c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericPointsUniformisationsWeilPairingGalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
namespace GlobalTheory.Poinc.TorCoord
end GlobalTheory.Poinc.TorCoord


