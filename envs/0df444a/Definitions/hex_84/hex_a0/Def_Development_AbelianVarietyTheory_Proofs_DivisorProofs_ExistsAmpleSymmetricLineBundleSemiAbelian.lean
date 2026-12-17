-- Prove2me | Definitions.hex_84.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAmpleSymmetricLineBundleSemiAbelian
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAmpleSymmetricLineBundleSemiAbelian
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:05:17.792054+00:00
-- url     : https://prove2.me/theorems/84a07b89-c308-5030-b665-afa04c9a5bb2
-- title:
--   Exists Ample Symmetric Line Bundle Semi Abelian
-- statement:
--   Definitions and structural lemmas for Exists Ample Symmetric Line Bundle Semi Abelian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAmpleSymmetricLineBundleSemiAbelian.lean

import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_66.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineNonzeroLocusDescendFlatBaseChangeStatement
import Definitions.hex_83.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAmpleSymmetricLineBundleGrpSchemeStatement
import Definitions.hex_99.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineNonzeroLocusUnitClosedFibreSemiAbStatement
import Definitions.hex_64.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTheoremOfSquareSemiAbelianGenericAbelianStatement
import Definitions.hex_a0.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineNonzeroLocusFlatLocalBaseChangeStatement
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
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
namespace GlobalTheory.SymAmple
end GlobalTheory.SymAmple


