-- Prove2me | Definitions.hex_88.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentImageNDividedPointGaloisConjEquivStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentImageNDividedPointGaloisConjEquivStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:34:20.617757+00:00
-- url     : https://prove2.me/theorems/8855adaa-101c-5f0a-be6f-55f4d6e9a812
-- title:
--   Idempotent Image NDivided Point Galois Conj Equiv Statement
-- statement:
--   Definitions and structural lemmas for Idempotent Image NDivided Point Galois Conj Equiv Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentImageNDividedPointGaloisConjEquivStatement.lean

import Mathlib
import Definitions.hex_37.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentImageNDividedPointGaloisConjEquiv
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_fe.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GtPtAct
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


