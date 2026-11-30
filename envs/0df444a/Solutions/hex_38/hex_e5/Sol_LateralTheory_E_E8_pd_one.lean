-- Prove2me | solution 1 for LateralTheory.E.E8.pd_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:21:59.65938+00:00
-- url     : https://prove2.me/submissions/75770c27-a626-4b89-af64-b2179105a79f

import Definitions.hex_44.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterEEight
import Definitions.hex_ad.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_CupUnitChernKummerLaws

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
open LateralTheory LateralTheory.E LateralTheory.E.E8
namespace LateralTheory.E.E8
theorem _root_.solution (X : Scheme.{0}) (d : ℕ) : PD 1 X d := by
  have hs : ∀ n i : ℤ, Subsingleton (Ht 1 (sch.obj X) n i) := fun n i => Module.subsingleton (ZMod 1) _
  have := hs (2 * d) d
  let _ : Unique (Ht 1 (sch.obj X) (2 * d) d) := uniqueOfSubsingleton 0
  refine ⟨AddEquiv.ofUnique, fun n i φ => ⟨0, fun b => Subsingleton.elim _ _, fun y _ => (hs n i).elim _ _⟩⟩
end LateralTheory.E.E8
