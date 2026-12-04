-- Prove2me | Definitions.hex_32.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFixedComplexPointOfFixedFieldPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFixedComplexPointOfFixedFieldPoint
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T11:26:54.551005+00:00
-- url     : https://prove2.me/theorems/32db77b2-4e6f-5593-92d1-1a17347d3048
-- title:
--   Exists Fixed Complex Point Of Fixed Field Point
-- statement:
--   Definitions and structural lemmas for Exists Fixed Complex Point Of Fixed Field Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFixedComplexPointOfFixedFieldPoint.lean

import Mathlib
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_e2.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFieldOfValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.DefPt ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix Classical
open AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.FixedCx
open Cardinal
end GlobalTheory.FixedCx


