-- Prove2me | Definitions.hex_22.hex_8c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitOnSpec
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitOnSpec
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:48:50.266837+00:00
-- url     : https://prove2.me/theorems/228c0e70-f4a0-52ca-aa6f-6cb78a36899a
-- title:
--   Split On Spec
-- statement:
--   Definitions and structural lemmas for Split On Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/SplitOnSpec.lean

import Definitions.hex_bb.hex_aa.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitsOfSplitOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace UpperTheory.Ru.crystallineComparison
open UpperTheory.Gal.crystallineComparison
def pt {W : Scheme.{0}} {R : Type} [CommRing R] (m : Spec (CommRingCat.of R) ⟶ W) : Γ(W, ⊤) →+* R :=
  (m.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom).hom
end UpperTheory.Ru.crystallineComparison


