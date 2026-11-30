-- Prove2me | Definitions.hex_94.hex_c0.Def_Development_EtaleCohomology_EtaleSheaves_DiagramDescent
-- name    : Development_EtaleCohomology_EtaleSheaves_DiagramDescent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:11:39.163643+00:00
-- url     : https://prove2.me/theorems/94c0786a-ea0c-584d-9490-9c36bd6b4af7
-- title:
--   Diagram Descent
-- statement:
--   Definitions and structural lemmas for Diagram Descent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagramDescent.lean

import Definitions.hex_24.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_LeafReducedSmooth
import Definitions.hex_45.hex_61.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendMapPf
import Definitions.hex_74.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjGluePf
import Definitions.hex_1a.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclDescendPf
import Definitions.hex_d8.hex_bb.Def_Development_EtaleCohomology_EtaleSheaves_DgMapIsPullback
import Definitions.hex_f2.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LeafPairRelPf
import Definitions.hex_6a.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_LeafTripleFPPf
import Theorems.hex_6a.hex_cb.Thm_LateralTheory_E_LeafPairFPPf_toR_incl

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
  LateralTheory.E.LeafDescendFPPf
namespace LateralTheory.E.DiagramDescent
theorem cond {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {R R' : Subalgebra k Ω} (hR : R ≤ R')
    {C D : Scheme.{0}} {g : D ⟶ Sp R} {v : C ⟶ D} {c : C ⟶ Sp Ω} (h : IsPullback v c g (toR R)) :
    v ≫ g = (c ≫ toR R') ≫ incl hR := by
  rw [Category.assoc, LateralTheory.E.LeafDescendMapPf.toR_incl]; exact h.w
end LateralTheory.E.DiagramDescent
end


