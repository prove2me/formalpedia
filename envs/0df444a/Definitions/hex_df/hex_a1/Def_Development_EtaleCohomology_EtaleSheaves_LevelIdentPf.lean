-- Prove2me | Definitions.hex_df.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LevelIdentPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LevelIdentPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:30.130272+00:00
-- url     : https://prove2.me/theorems/dfa14e3a-c6b6-5ffc-ba20-eb421ec2ff57
-- title:
--   Level Ident Pf
-- statement:
--   Definitions and structural lemmas for Level Ident Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LevelIdentPf.lean

import Definitions.hex_a7.hex_fb.Def_Development_EtaleCohomology_EtaleSheaves_DescentInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.E.LevelIdentPf
def FreeSingleHomotopyEquivDiscreteChains : Prop := ∀ (R : Type) [CommRing R], ∃ e : ∀ P : PSh, HomotopyEquiv (sgl ((free R).obj P)) ((chains R).obj (disc.obj P)),
  (∀ P, sglι _ ≫ (e P).hom.f 0 = (chainsXIso R (disc.obj P) 0).inv) ∧
  ∀ {P Q : PSh} (f : P ⟶ Q), (e P).hom ≫ (chains R).map (disc.map f) =
    (CochainComplex.singleFunctor (Shv R) 0).map ((free R).map f) ≫ (e Q).hom
variable {R : Type} [CommRing R]
end LateralTheory.E.LevelIdentPf


