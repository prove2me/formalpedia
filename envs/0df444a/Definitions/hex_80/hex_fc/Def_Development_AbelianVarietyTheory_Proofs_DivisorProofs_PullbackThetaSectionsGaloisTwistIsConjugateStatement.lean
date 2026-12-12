-- Prove2me | Definitions.hex_80.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackThetaSectionsGaloisTwistIsConjugateStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackThetaSectionsGaloisTwistIsConjugateStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:56:02.700421+00:00
-- url     : https://prove2.me/theorems/80fcc2dc-ed6b-5d06-add0-97cd04eded7a
-- title:
--   Pullback Theta Sections Galois Twist Is Conjugate Statement
-- statement:
--   Definitions and structural lemmas for Pullback Theta Sections Galois Twist Is Conjugate Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackThetaSectionsGaloisTwistIsConjugateStatement.lean

import Mathlib
import Definitions.hex_62.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackThetaSectionsGaloisTwistIsConjugate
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


