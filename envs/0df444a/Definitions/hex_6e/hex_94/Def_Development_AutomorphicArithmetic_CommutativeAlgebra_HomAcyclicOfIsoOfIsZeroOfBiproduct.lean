-- Prove2me | Definitions.hex_6e.hex_94.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_HomAcyclicOfIsoOfIsZeroOfBiproduct
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_HomAcyclicOfIsoOfIsZeroOfBiproduct
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:47:46.869261+00:00
-- url     : https://prove2.me/theorems/6e943bd7-736f-40c5-97b9-5b2f824bc86e
-- title:
--   Hom Acyclic Of Iso Of Is Zero Of Biproduct
-- statement:
--   Definitions and structural lemmas for Hom Acyclic Of Iso Of Is Zero Of Biproduct, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/HomAcyclicOfIsoOfIsZeroOfBiproduct.lean

import Mathlib
import Definitions.hex_b2.hex_f8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CompLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafGhostCut UpperTheory.Et.Loc
namespace UpperTheory.AdditiveHomTwist
universe v₁ v₂ u₁ u₂
variable {B : Scheme.{0}} {q : ℕ}
noncomputable def hm {P P' : B.Etale ⥤ Shv (ZMod q)} (φ : P ⟶ P') (J : Shv (ZMod q)) : HP P' J ⟶ HP P J :=
  Functor.whiskerRight (NatTrans.op φ) _
end UpperTheory.AdditiveHomTwist


