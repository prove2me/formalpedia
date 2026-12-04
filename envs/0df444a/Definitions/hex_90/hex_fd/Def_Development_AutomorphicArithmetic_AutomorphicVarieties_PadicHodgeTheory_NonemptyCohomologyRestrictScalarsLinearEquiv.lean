-- Prove2me | Definitions.hex_90.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_NonemptyCohomologyRestrictScalarsLinearEquiv
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_NonemptyCohomologyRestrictScalarsLinearEquiv
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:13:11.306932+00:00
-- url     : https://prove2.me/theorems/90fd6bff-3b08-50d4-9f0d-a8bb9b967876
-- title:
--   Nonempty Cohomology Restrict Scalars Linear Equiv
-- statement:
--   Definitions and structural lemmas for Nonempty Cohomology Restrict Scalars Linear Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/NonemptyCohomologyRestrictScalarsLinearEquiv.lean

import Definitions.hex_7d.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TateDefs
import Definitions.hex_a6.hex_42.Def_ReciprocityTheory_GroupCohomology_ImportsAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology
def P2M_NonemptyCohomologyRestrictScalarsLinearEquiv_subEq {Q A X : Type} [CommRing Q] [CommRing A] [Algebra Q A] [AddCommGroup X] [Module A X]
    [Module Q X] [IsScalarTower Q A X] (Z' : Submodule Q X) (Z : Submodule A X)
    (hZ : ∀ x, x ∈ Z' ↔ x ∈ Z) : Z' ≃ₗ[Q] Z where
  toFun x := ⟨x.1, (hZ _).1 x.2⟩
  invFun x := ⟨x.1, (hZ _).2 x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl


