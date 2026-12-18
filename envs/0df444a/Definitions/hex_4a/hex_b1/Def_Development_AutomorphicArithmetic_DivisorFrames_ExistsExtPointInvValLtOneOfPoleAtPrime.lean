-- Prove2me | Definitions.hex_4a.hex_b1.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsExtPointInvValLtOneOfPoleAtPrime
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ExistsExtPointInvValLtOneOfPoleAtPrime
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T06:50:31.047247+00:00
-- url     : https://prove2.me/theorems/4ab1074a-974a-5de4-94b1-36a29c0de26b
-- title:
--   Exists Ext Point Inv Val Lt One Of Pole At Prime
-- statement:
--   Definitions and structural lemmas for Exists Ext Point Inv Val Lt One Of Pole At Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsExtPointInvValLtOneOfPoleAtPrime.lean

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_77.hex_18.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteTypeDomainExtensionPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp
open scoped Classical


