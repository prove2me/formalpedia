-- Prove2me | Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PPolySections
-- name    : GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PPolySections
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T02:33:09.717697+00:00
-- url     : https://prove2.me/theorems/65bfe411-0c6b-5b35-bf4a-9b75aca95478
-- title:
--   PPoly Sections
-- statement:
--   Definitions and structural lemmas for PPoly Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPolySections.lean

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace GroundTheory.Arith.SchemeCoh
  GroundTheory.Arith.SchemeCoh.ProjSpace MvPolynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra algebraOfOver
noncomputable section
namespace SectionsLatticeFS.PolySections
variable {A : Type u} [CommRing A] {N : ℕ}
variable (A N) in

def lpoly (n : ℕ) (s : (ProjScheme.self A N).H0 (ProjScheme.twistN A N n)) : Laurent A N :=
  lval (globalCocycle (twistAb A N n) (cover A N) s).1 (fun _ => 0)
end SectionsLatticeFS.PolySections
end
end GroundTheory.Heights₂.Heights


