-- Prove2me | Definitions.hex_4f.hex_6c.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFinitenessBaseChange
-- name    : Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFinitenessBaseChange
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:09:24.004832+00:00
-- url     : https://prove2.me/theorems/4f6c18e5-f855-5fe9-9800-d5445ac82d6d
-- title:
--   Spreading Out Quasi Finiteness Base Change
-- statement:
--   Definitions and structural lemmas for Spreading Out Quasi Finiteness Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpreadingOutQuasiFinitenessBaseChange.lean

import Definitions.hex_d6.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFiniteness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut
namespace LateralTheory.E.SpreadingOutQuasiFinitenessBaseChange
theorem toR_incl {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {R R' : Subalgebra k Ω} (hR : R ≤ R') :
    toR R' ≫ incl hR = toR R := by
  rw [← Spec.map_comp]; rfl
end LateralTheory.E.SpreadingOutQuasiFinitenessBaseChange
end


