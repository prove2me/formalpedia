-- Prove2me | Definitions.hex_75.hex_ff.Def_USubmissionJointThirtyCoreClassify
-- name    : USubmissionJointThirtyCoreClassify
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T14:43:23.748228+00:00
-- url     : https://prove2.me/theorems/75ff42f2-ecce-5f05-bfda-35d6127ab55e
-- title:
--   U module Submission.JointThirtyCoreClassify
-- statement:
--   Modules of the unit-distance grid obstruction: the 6x5 grid obstruction (30 indexed edges), spanning-tree complement and radical separation assembled into Bound 30. mvp593/math unit-distance-grid (Rohan Arun construction).
-- source:
--   mvp593/math unit-distance-grid/publish (Apache-2.0; Rohan Arun construction). Retargeted to Lean v4.33.1/Mathlib 0df444a (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', posLog_le_posLog argument fix, convert fixes).

import Definitions.hex_65.hex_92.Def_USubmissionJointThirtyDefs

/-! From propagation of collinearity to the geometric cases of the fixed core. -/
namespace GridRefinement.JointThirty

variable {F : Type*} [Field F]

/-- If a left vertex, distinct from the endpoints of a line, lies on that line,
then the entire left family lies on the line. -/
def PropagatesLeft (x : Vertices → F × F) : Prop :=
  ∀ a b (i : Fin 6), a ≠ .inl i → b ≠ .inl i → area (x a) (x b) (x (.inl i)) = 0 →
    ∀ j : Fin 6, area (x a) (x b) (x (.inl j)) = 0

/-- The same propagation rule for the right family. -/
def PropagatesRight (x : Vertices → F × F) : Prop :=
  ∀ a b (i : Fin 5), a ≠ .inr i → b ≠ .inr i → area (x a) (x b) (x (.inr i)) = 0 →
    ∀ j : Fin 5, area (x a) (x b) (x (.inr j)) = 0

theorem area_rebase {a b c d t : F × F} (hab : a.1 ≠ b.1)
    (hc : area a b c = 0) (hd : area a b d = 0) (ht : area a b t = 0) :
    area c d t = 0 := by
  have h : (b.1 - a.1) * area c d t = 0 := by
    unfold area at *
    linear_combination (d.1 - c.1) * ht - (t.1 - c.1) * hd + (t.1 - d.1) * hc
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab.symm)

/-- If collinearity propagates along each family, a mixed collinearity puts the
entire grid on one line. In the absence of a common line, within-family
collinearity is equivalent to that family lying on a line. -/
theorem coreData_of_propagates (p : Fin 6 → F × F) (q : Fin 5 → F × F)
    (hx : Function.Injective fun v => (Sum.elim p q v).1)
    (hL : PropagatesLeft (Sum.elim p q)) (hR : PropagatesRight (Sum.elim p q))
    (hquad : (∀ i j k, i ≠ j → i ≠ k → j ≠ k → area (p i) (p j) (p k) ≠ 0) → QuadClosure p q) :
    CoreData p q := by
  have hp : Function.Injective fun i => (p i).1 := hx.comp Sum.inl_injective
  have hq : Function.Injective fun j => (q j).1 := hx.comp Sum.inr_injective
  have hcross (i : Fin 6) (j : Fin 5) : (p i).1 ≠ (q j).1 :=
    fun h => Sum.inl_ne_inr (hx (a₁ := .inl i) (a₂ := .inr j) h)
  refine ⟨hp, hq, hcross, ?_⟩
  let common : Prop := OnLine p ∧ ∀ j, area (p 0) (p 1) (q j) = 0
  by_cases hcommon : common
  · exact Or.inl hcommon
  apply Or.inr
  have hmixL (i j : Fin 6) (k : Fin 5) (hij : i ≠ j) : area (p i) (p j) (q k) ≠ 0 := by
    intro h
    apply hcommon
    have hr : ∀ t, area (p i) (p j) (q t) = 0 := hR (.inl i) (.inl j) k (by simp) (by simp) h
    have hpi : area (q 0) (q 1) (p i) = 0 :=
      area_rebase (hp.ne hij) (hr 0) (hr 1) (by simp [area])
    have hl : ∀ t, area (q 0) (q 1) (p t) = 0 := hL (.inr 0) (.inr 1) i (by simp) (by simp) hpi
    have hq' (t : Fin 5) : area (q 0) (q 1) (q t) = 0 := area_rebase (hp.ne hij) (hr 0) (hr 1) (hr t)
    exact ⟨fun t => area_rebase (hq.ne (by decide)) (hl 0) (hl 1) (hl t),
      fun t => area_rebase (hq.ne (by decide)) (hl 0) (hl 1) (hq' t)⟩
  have hmixR (i j : Fin 5) (k : Fin 6) (hij : i ≠ j) : area (q i) (q j) (p k) ≠ 0 := by
    intro h
    apply hcommon
    have hl : ∀ t, area (q i) (q j) (p t) = 0 := hL (.inr i) (.inr j) k (by simp) (by simp) h
    have hqi : area (p 0) (p 1) (q i) = 0 :=
      area_rebase (hq.ne hij) (hl 0) (hl 1) (by simp [area])
    exact ⟨fun t => area_rebase (hq.ne hij) (hl 0) (hl 1) (hl t),
      hR (.inl 0) (.inl 1) i (by simp) (by simp) hqi⟩
  refine ⟨hmixL, hmixR, ?_⟩
  have hpLine (i j k : Fin 6) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (h : area (p i) (p j) (p k) = 0) : OnLine p := by
    have hl : ∀ t, area (p i) (p j) (p t) = 0 := hL (.inl i) (.inl j) k (by simpa) (by simpa) h
    exact fun t => area_rebase (hp.ne hij) (hl 0) (hl 1) (hl t)
  have hqLine (h : area (q 0) (q 1) (q 2) = 0) : OnLine q :=
    hR (.inr 0) (.inr 1) 2 (by decide) (by decide) h
  by_cases hl : OnLine p <;> by_cases hr : OnLine q
  · exact Or.inl ⟨hl, hr⟩
  · exact Or.inr (Or.inl ⟨hl, fun h => hr (hqLine h)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨fun h => hl (hpLine 0 1 2 (by decide) (by decide) (by decide) h), hr⟩))
  · have harea (i j k : Fin 6) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
        area (p i) (p j) (p k) ≠ 0 := fun h => hl (hpLine i j k hij hik hjk h)
    exact Or.inr (Or.inr (Or.inr ⟨harea 0 1 2 (by decide) (by decide) (by decide),
      fun h => hr (hqLine h), hquad harea⟩))

end GridRefinement.JointThirty


