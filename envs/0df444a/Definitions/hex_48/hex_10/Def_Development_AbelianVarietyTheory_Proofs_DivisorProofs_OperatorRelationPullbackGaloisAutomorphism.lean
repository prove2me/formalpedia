-- Prove2me | Definitions.hex_48.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OperatorRelationPullbackGaloisAutomorphism
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OperatorRelationPullbackGaloisAutomorphism
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:28:39.748761+00:00
-- url     : https://prove2.me/theorems/48103ad0-284c-5870-b99d-8c0c86c8628c
-- title:
--   Operator Relation Pullback Galois Automorphism
-- statement:
--   Definitions and structural lemmas for Operator Relation Pullback Galois Automorphism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OperatorRelationPullbackGaloisAutomorphism.lean

import Mathlib
import Definitions.hex_14.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenCastIsGen
import Definitions.hex_1c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackThetaFamilyGaloisTwistBijective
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
noncomputable section
namespace GlobalTheory.Mum.Conj.PhiTw
open GlobalTheory.FieldBaseChange GlobalTheory.Mum.Conj.FamBij
variable {R : Type} [CommRing R] [IsDomain R]
end GlobalTheory.Mum.Conj.PhiTw
namespace GlobalTheory.Mum.Conj.PhiTw
open GlobalTheory.FieldBaseChange GlobalTheory.Mum.Conj.FamBij
end GlobalTheory.Mum.Conj.PhiTw


