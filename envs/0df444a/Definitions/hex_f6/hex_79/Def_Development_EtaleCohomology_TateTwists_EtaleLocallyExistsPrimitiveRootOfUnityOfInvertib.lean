-- Prove2me | Definitions.hex_f6.hex_79.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib
-- name    : Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:21:52.632207+00:00
-- url     : https://prove2.me/theorems/f6793546-40c8-5077-a994-4f61ff180f2a
-- title:
--   Etale Locally Exists Primitive Root Of Unity Of Invertib
-- statement:
--   Definitions and structural lemmas for Etale Locally Exists Primitive Root Of Unity Of Invertib, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib.lean

import Definitions.hex_44.hex_8c.Def_Development_EtaleCohomology_TateTwists_EtalePrimitiveRootsExistLocally
import Definitions.hex_c2.hex_e7.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionLocallyIffOfPresheafFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.EtaleFoundations.PrimLocPf
end LateralTheory.EtaleFoundations.PrimLocPf
namespace LateralTheory.EtaleFoundations
def EtaleLocallyExistsPrimitiveRootOfUnityOfInvertibleOrder : Prop :=
  ∀ (q : ℕ) [NeZero q] (U : Scheme.{0}), IsUnit (q : Γ(U, ⊤)) →
    Loc U fun V _ => Nonempty (Prim q Γ(V, ⊤))
def EtaleLocallyKummerRootsOfUnits : Prop :=
  ∀ (q : ℕ) [NeZero q] (U : Scheme.{0}), IsUnit (q : Γ(U, ⊤)) → ∀ u : (Γ(U, ⊤))ˣ,
    Loc U fun V g => ∃ v : (Γ(V, ⊤))ˣ, v ^ q = Units.map g.appTop.hom.toMonoidHom u
end LateralTheory.EtaleFoundations


