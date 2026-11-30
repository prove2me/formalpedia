-- Prove2me | Definitions.hex_1f.hex_e6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MultiplicativeGroupHomExistsUniqueOfUnit
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_MultiplicativeGroupHomExistsUniqueOfUnit
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:33:56.475137+00:00
-- url     : https://prove2.me/theorems/1fe60702-5798-58b3-9b4c-903cd835a1f2
-- title:
--   Multiplicative Group Hom Exists Unique Of Unit
-- statement:
--   Definitions and structural lemmas for Multiplicative Group Hom Exists Unique Of Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MultiplicativeGroupHomExistsUniqueOfUnit.lean

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_de.hex_8c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocalQuotientHomExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
namespace UpperTheory.GqPt
noncomputable def sec {X : Scheme.{0}} {R : CommRingCat.{0}} (f : X ⟶ Spec R) : R ⟶ Γ(X, ⊤) :=
  (Scheme.ΓSpecIso R).inv ≫ f.appTop
end UpperTheory.GqPt


