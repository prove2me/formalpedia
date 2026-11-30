-- Prove2me | solution 1 for SphereOddDegree.exists_loop_projMonodromyPerm_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:50:26.342673+00:00
-- url     : https://prove2.me/submissions/13ba8351-146a-46b9-8dd6-e7e4b8d93b6d

import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
import Mathlib.Analysis.Normed.Module.Connected
import Definitions.hex_83.hex_86.Def_NRR_OddSphereDegree_MonodromyNontrivial
import Theorems.hex_65.hex_b3.Thm_SphereOddDegree_joined_antipode
import Theorems.hex_c7.hex_38.Thm_SphereOddDegree_projMonodromy_mk_of_lift
import Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
import Theorems.hex_b8.hex_d8.Thm_SphereOddDegree_ne_neg_self
import Theorems.hex_75.hex_7e.Thm_SphereOddDegree_proj_eq_proj_neg
import Theorems.hex_bb.hex_54.Thm_SphereOddDegree_proj_surjective
attribute [local ext] SphereOddDegree.RP.hom_ext



set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) (x : RP n) :
    ∃ γ : Path.Homotopic.Quotient x x, projMonodromyPerm n γ ≠ 1 := by
  obtain ⟨e, rfl⟩ := proj_surjective n x
  obtain ⟨p, -⟩ : ∃ p : Path e (-e), True := ⟨(joined_antipode n hn e).somePath, trivial⟩
  set γ_path : Path (proj n e) (proj n e) := (p.map (proj n).continuous).cast rfl (proj_eq_proj_neg e)
  refine ⟨⟦γ_path⟧, ?_⟩
  intro h
  have h_mono : (projMonodromy n ⟦γ_path⟧ ⟨e, rfl⟩ : Sphere n) = -e := by
    have h_lift := projMonodromy_mk_of_lift n γ_path ⟨e, rfl⟩ p.toContinuousMap (by ext t; rfl) p.source
    exact h_lift.trans p.target
  have h_val : (projMonodromy n ⟦γ_path⟧ ⟨e, rfl⟩ : Sphere n) = e := by
    have h_app := congrArg Subtype.val (congrFun (congrArg Equiv.toFun h) ⟨e, rfl⟩)
    exact h_app
  rw [h_mono] at h_val
  exact (ne_neg_self e).symm h_val
end SphereOddDegree
