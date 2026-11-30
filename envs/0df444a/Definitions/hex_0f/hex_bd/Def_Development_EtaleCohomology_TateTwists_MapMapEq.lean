-- Prove2me | Definitions.hex_0f.hex_bd.Def_Development_EtaleCohomology_TateTwists_MapMapEq
-- name    : Development_EtaleCohomology_TateTwists_MapMapEq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T21:53:46.330298+00:00
-- url     : https://prove2.me/theorems/0fbd5884-1879-564e-91cf-2fc78b4122a7
-- title:
--   Map Map Eq
-- statement:
--   Definitions and structural lemmas for Map Map Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/MapMapEq.lean

import Definitions.hex_fd.hex_f8.Def_Development_EtaleCohomology_TateTwists_columnPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct
namespace LateralTheory.EtaleFoundations.columnPf
def kerLoc : Prop :=
  ∀ (R : Type) [CommRing R] (M : Shv R) (P : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)) (φ : P ⟶ M.obj),
    (∀ (U : Scheme.{0}) (y : Sec M U), Loc U fun V g => ∃ x, (φ.app (op V)).hom x = Sec.res g y) →
    (∀ (U : Scheme.{0}) (x : P.obj (op U)), (φ.app (op U)).hom x = 0 → Loc U fun _ g => (P.map g.op).hom x = 0) →
    ∀ (G : Shv R) (V : Scheme.{0}) (u : Sec G V ⊗[ULift.{1} R] P.obj (op V)),
      TensorProduct.map LinearMap.id (φ.app (op V)).hom u = 0 →
      Loc V fun _ k => TensorProduct.map (G.obj.map k.op).hom (P.map k.op).hom u = 0
end LateralTheory.EtaleFoundations.columnPf


