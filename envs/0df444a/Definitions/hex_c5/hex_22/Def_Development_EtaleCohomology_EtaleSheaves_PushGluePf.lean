-- Prove2me | Definitions.hex_c5.hex_22.Def_Development_EtaleCohomology_EtaleSheaves_PushGluePf
-- name    : Development_EtaleCohomology_EtaleSheaves_PushGluePf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T16:14:38.202866+00:00
-- url     : https://prove2.me/theorems/c522db04-ef68-5549-887d-63e43f35458f
-- title:
--   Push Glue Pf
-- statement:
--   Definitions and structural lemmas for Push Glue Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PushGluePf.lean

import Definitions.hex_2c.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_KillCokOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.KillCokPf.Asm
open scoped TensorProduct
namespace LateralTheory.E.PushGluePf
abbrev pS (R : Type) [CommRing R] (F : Shv R) (n : ℤ) {A B : CommRingCat.{0}} (f : A ⟶ B) :
    H R (sch.obj (Spec A)) F n →+ H R (sch.obj (Spec B)) F n :=
  pull R (sch.map (Spec.map f)) F n
abbrev ev {ι : Type} (Y : ι → CommRingCat.{0}) (j : ι) : CommRingCat.of (∀ k, Y k) ⟶ Y j :=
  CommRingCat.ofHom (Pi.evalRingHom (fun k => Y k) j)
end LateralTheory.E.PushGluePf


