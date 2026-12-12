-- Prove2me | Definitions.hex_16.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackThetaSectionsGaloisTwistBijectiveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackThetaSectionsGaloisTwistBijectiveStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:55:29.265534+00:00
-- url     : https://prove2.me/theorems/16e93229-9c43-5871-ae24-5fa71ed57502
-- title:
--   Pullback Theta Sections Galois Twist Bijective Statement
-- statement:
--   Definitions and structural lemmas for Pullback Theta Sections Galois Twist Bijective Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackThetaSectionsGaloisTwistBijectiveStatement.lean

import Mathlib
import Definitions.hex_6a.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackThetaSectionsGaloisTwistBijective
import Definitions.hex_14.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenCastIsGen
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
open GlobalTheory.Mum GlobalTheory.Mum.Conj


