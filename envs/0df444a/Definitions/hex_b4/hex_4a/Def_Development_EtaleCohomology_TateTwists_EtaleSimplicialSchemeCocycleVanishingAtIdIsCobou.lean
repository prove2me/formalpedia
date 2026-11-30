-- Prove2me | Definitions.hex_b4.hex_4a.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialSchemeCocycleVanishingAtIdIsCobou
-- name    : Development_EtaleCohomology_TateTwists_EtaleSimplicialSchemeCocycleVanishingAtIdIsCobou
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:39:14.800146+00:00
-- url     : https://prove2.me/theorems/b44a0e22-4f26-5912-885f-f029f8fbba65
-- title:
--   Etale Simplicial Scheme Cocycle Vanishing At Id Is Cobou
-- statement:
--   Definitions and structural lemmas for Etale Simplicial Scheme Cocycle Vanishing At Id Is Cobou, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialSchemeCocycleVanishingAtIdIsCobou.lean

import Definitions.hex_c7.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainExistsFromNaturalSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.EtaleFoundations
end LateralTheory.EtaleFoundations
namespace LateralTheory.EtaleFoundations
noncomputable def cobB {R : Type} [CommRing R] (X : Scheme.{0}) (I : Cx R) (m n : ℤ) (hmn : m + 1 = n)
    (α : Cochain ((chains R).obj (sch.obj X)) I n) :
    ∀ (p : ℕ) (s : ℤ), -(p : ℤ) + m = s → ∀ U : Scheme.{0}, Sx (sch.obj X) p U → Sec (I.X s) U :=
  fun p s h U x => if p % 2 = 1 then ((n.negOnePow : ℤ)) • ev α (p + 1) s (by push_cast; omega) U
    (show Sx (sch.obj X) (p + 1) U from (x : U ⟶ X)) else 0
end LateralTheory.EtaleFoundations


