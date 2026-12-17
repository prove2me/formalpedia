-- Prove2me | Definitions.hex_d5.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisionPointCharactersGaloisFixedOfRationalBaseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisionPointCharactersGaloisFixedOfRationalBaseStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:27:37.844832+00:00
-- url     : https://prove2.me/theorems/d5431d1e-e1fc-5cc9-a228-a82ad3b56241
-- title:
--   Division Point Characters Galois Fixed Of Rational Base Statement
-- statement:
--   Definitions and structural lemmas for Division Point Characters Galois Fixed Of Rational Base Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisionPointCharactersGaloisFixedOfRationalBaseStatement.lean

import Mathlib
import Definitions.hex_b5.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisionPointCharactersGaloisFixedOfRationalBase
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_fe.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GtPtAct
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.Mum


