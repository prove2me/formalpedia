-- Prove2me | Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:13:40.261677+00:00
-- url     : https://prove2.me/theorems/52113bd7-553a-49a5-9aa9-7b2d97a9664c
-- title:
--   Ord Eq Zero Of Under Eq Bot
-- statement:
--   Definitions and structural lemmas for Ord Eq Zero Of Under Eq Bot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdEqZeroOfUnderEqBot.lean

import Mathlib
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
namespace GlobalTheory.SteinFibre
noncomputable def under {X : Scheme.{0}} (z : X) : Ideal Γ(X, ⊤) :=
  Ideal.comap (X.presheaf.germ ⊤ z trivial).hom (IsLocalRing.maximalIdeal (X.presheaf.stalk z))
instance under_isPrime {X : Scheme.{0}} (z : X) : (under z).IsPrime :=
  Ideal.comap_isPrime _ _
end GlobalTheory.SteinFibre


