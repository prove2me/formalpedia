-- Prove2me | Definitions.hex_bf.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricLiftGaloisTwistOfConjugatePointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricLiftGaloisTwistOfConjugatePointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:03:48.637326+00:00
-- url     : https://prove2.me/theorems/bf85a8d1-3a81-56d6-97e0-6bd4c45bf605
-- title:
--   Symmetric Lift Galois Twist Of Conjugate Point Statement
-- statement:
--   Definitions and structural lemmas for Symmetric Lift Galois Twist Of Conjugate Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricLiftGaloisTwistOfConjugatePointStatement.lean

import Mathlib
import Definitions.hex_cb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricLiftGaloisTwistOfConjugatePoint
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


