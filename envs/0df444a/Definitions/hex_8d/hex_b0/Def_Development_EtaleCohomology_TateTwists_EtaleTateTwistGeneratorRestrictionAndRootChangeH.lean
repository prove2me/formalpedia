-- Prove2me | Definitions.hex_8d.hex_b0.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistGeneratorRestrictionAndRootChangeH
-- name    : Development_EtaleCohomology_TateTwists_EtaleTateTwistGeneratorRestrictionAndRootChangeH
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T21:54:33.093351+00:00
-- url     : https://prove2.me/theorems/8db0d98b-669f-5c96-85e1-ce4961ebb32b
-- title:
--   Etale Tate Twist Generator Restriction And Root Change H
-- statement:
--   Definitions and structural lemmas for Etale Tate Twist Generator Restriction And Root Change H, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistGeneratorRestrictionAndRootChangeH.lean

import Definitions.hex_5a.hex_1e.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistLocalGenerationAndRootCompatOfPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
namespace LateralTheory.EtaleFoundations.GenIsoSurjRootPf
end LateralTheory.EtaleFoundations.GenIsoSurjRootPf
def LateralTheory.EtaleFoundations.EtalePrimitiveRootsLocallyPowersOfEachOther : Prop :=
  ∀ (q : ℕ) [NeZero q] (U : Scheme.{0}) (ζ ξ : Prim q Γ(U, ⊤)),
    Loc U fun _ g => ∃ a : (ZMod q)ˣ, g.appTop.hom ξ.1 = g.appTop.hom ζ.1 ^ (a : ZMod q).val
namespace LateralTheory.EtaleFoundations.GenIsoSurjRootPf
end LateralTheory.EtaleFoundations.GenIsoSurjRootPf


