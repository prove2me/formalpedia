-- Prove2me | Definitions.hex_b5.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisionPointCharactersGaloisFixedOfRationalBase
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisionPointCharactersGaloisFixedOfRationalBase
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:59:35.168036+00:00
-- url     : https://prove2.me/theorems/b5a101f7-99b4-53f8-a807-ef6fda491ddc
-- title:
--   Division Point Characters Galois Fixed Of Rational Base
-- statement:
--   Definitions and structural lemmas for Division Point Characters Galois Fixed Of Rational Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisionPointCharactersGaloisFixedOfRationalBase.lean

import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_fe.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GtPtAct
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_8b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtActIffEqGtSmul
import Definitions.hex_f9.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePointNthMultipleGaloisFixedPointStatement
import Definitions.hex_6c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterValuesGaloisFixedOfIdempotentTorsionStatement
import Definitions.hex_ce.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGtPointInvolutionActionSubOfIdempotentStatement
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
open GlobalTheory.TorusExt
attribute [local instance] GlobalTheory.TorusExt.gtGroup
namespace GlobalTheory.Mum.RatChar
end GlobalTheory.Mum.RatChar


