-- Prove2me | Definitions.hex_e0.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_PropertyDescent_BaseChange
-- name    : Development_EtaleCohomology_EtaleSheaves_PropertyDescent_BaseChange
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:57:14.410066+00:00
-- url     : https://prove2.me/theorems/e02a56ce-1b94-4b02-9f00-74c52c09694f
-- title:
--   Base Change
-- statement:
--   Definitions and structural lemmas for Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PropertyDescent/BaseChange.lean

import Definitions.hex_42.hex_6b.Def_Development_EtaleCohomology_EtaleSheaves_PropertyDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendChainPf
  LateralTheory.E.LeafPropsDescendPf
namespace LateralTheory.E.LeafPropsDescendPf.BaseChange
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
theorem toR_incl {R R' : Subalgebra k Ω} (hR : R ≤ R') : toR R' ≫ incl hR = toR R := by
  rw [← Spec.map_comp]
  rfl
theorem cond {R R' : Subalgebra k Ω} (hR : R ≤ R') {C D : Scheme.{0}} {g : D ⟶ Sp R} {v : C ⟶ D}
    {c : C ⟶ Sp Ω} (h : IsPullback v c g (toR R)) : v ≫ g = (c ≫ toR R') ≫ incl hR := by
  rw [Category.assoc, toR_incl]; exact h.w
end LateralTheory.E.LeafPropsDescendPf.BaseChange
end


