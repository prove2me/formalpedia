-- Prove2me | solution 1 for DynSetCover.coverage
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:11:54.110097+00:00
-- url     : https://prove2.me/submissions/fb7a5006-d69a-4da7-a17c-4d7f6fe7a1c4

import Mathlib
import Definitions.hex_68.hex_e0.Def_DynSetCover_Algorithm

section
namespace DynSetCover.Dev.Cov

open DynSetCover

variable {inst : Instance}

/-- the invariant -/
def Inv (s : State inst) : Prop :=
  (∀ Q ∈ s.copies, Q.1 < s.next) ∧
  (∀ Q ∈ s.copies, s.P Q ⊆ inst.S Q.2) ∧
  (∀ e ∈ s.active, ∃ Q ∈ s.copies, e ∈ cov inst s Q ∧ e ∈ inst.S Q.2)

theorem inv_init : Inv (State.init inst) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [State.init]

theorem mem_cov {s : State inst} {Q : Copy inst} {e} : e ∈ cov inst s Q ↔ e ∈ s.U Q ∨ e ∈ s.R Q := by
  simp [cov]

theorem inv_exec {N : ℕ} {s : State inst} (h : Inv s) {o : Op inst} (ho : Applicable inst N s o) :
    Inv (exec inst s o) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases o with
  | opening S r =>
    have hfresh : ∀ Q ∈ s.copies, Q ≠ (s.next, S) := fun Q hQ hEq => by
      have := h1 Q hQ; rw [hEq] at this; simp at this
    refine ⟨?_, ?_, ?_⟩
    · intro Q hQ
      simp only [exec, Finset.mem_insert] at hQ ⊢
      rcases hQ with rfl | hQ
      · simp
      · have := h1 Q hQ; omega
    · intro Q hQ
      simp only [exec, Finset.mem_insert] at hQ ⊢
      rcases hQ with rfl | hQ
      · simp only [Function.update_self]
        intro e he
        exact (Finset.mem_filter.1 he).1
      · rw [Function.update_of_ne (hfresh Q hQ)]; exact h2 Q hQ
    · intro e he
      simp only [exec] at he ⊢
      obtain ⟨Q, hQ, hc, hS⟩ := h3 e he
      refine ⟨Q, Finset.mem_insert_of_mem hQ, ?_, hS⟩
      rw [mem_cov] at hc ⊢
      simp only [Function.update_of_ne (hfresh Q hQ)]
      exact hc
  | decCont Q e =>
    obtain ⟨hQ, heP⟩ := ho
    refine ⟨?_, ?_, ?_⟩
    · simpa [exec] using h1
    · intro Q' hQ'
      simp only [exec] at hQ' ⊢
      by_cases hq : Q' = Q
      · subst hq
        simp only [Function.update_self]
        exact (Finset.erase_subset _ _).trans (h2 Q' hQ')
      · rw [Function.update_of_ne hq]; exact h2 Q' hQ'
    · intro x hx
      simp only [exec] at hx ⊢
      by_cases hxe : x = e
      · subst hxe
        refine ⟨Q, hQ, ?_, h2 Q hQ heP⟩
        rw [mem_cov]; left; simp
      · obtain ⟨Q', hQ', hc, hS⟩ := h3 x hx
        refine ⟨Q', hQ', ?_, hS⟩
        rw [mem_cov] at hc ⊢
        by_cases hq : Q' = Q
        · subst hq
          simp only [if_true]
          rcases hc with hc | hc
          · left; exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxe, hc⟩)
          · right; exact Finset.mem_erase.2 ⟨hxe, hc⟩
        · simp only [hq, if_false]
          rcases hc with hc | hc
          · left; exact Finset.mem_erase.2 ⟨hxe, hc⟩
          · right; exact Finset.mem_erase.2 ⟨hxe, hc⟩
  | startInc Q e =>
    obtain ⟨hQ, hP, hR, hU, hdef, he⟩ := ho
    refine ⟨?_, ?_, ?_⟩
    · simpa [exec] using h1
    · simpa [exec] using h2
    · intro x hx
      simp only [exec] at hx ⊢
      obtain ⟨Q', hQ', hc, hS⟩ := h3 x hx
      refine ⟨Q', hQ', ?_, hS⟩
      rw [mem_cov] at hc ⊢
      by_cases hq : Q' = Q
      · subst hq
        simp only [Function.update_self]
        rcases hc with hc | hc
        · by_cases hxe : x = e
          · left; simp [hxe]
          · right; exact Finset.mem_erase.2 ⟨hxe, hc⟩
        · rw [hR] at hc; simp at hc
      · simp only [Function.update_of_ne hq]; exact hc
  | incCont Q e =>
    obtain ⟨hQ, hP, he⟩ := ho
    refine ⟨?_, ?_, ?_⟩
    · simpa [exec] using h1
    · simpa [exec] using h2
    · intro x hx
      simp only [exec] at hx ⊢
      obtain ⟨Q', hQ', hc, hS⟩ := h3 x hx
      refine ⟨Q', hQ', ?_, hS⟩
      rw [mem_cov] at hc ⊢
      by_cases hq : Q' = Q
      · subst hq
        simp only [Function.update_self]
        rcases hc with hc | hc
        · left; exact Finset.mem_insert_of_mem hc
        · by_cases hxe : x = e
          · left; simp [hxe]
          · right; exact Finset.mem_erase.2 ⟨hxe, hc⟩
      · simp only [Function.update_of_ne hq]; exact hc
  | commit Q =>
    refine ⟨?_, ?_, ?_⟩
    · simpa [exec] using h1
    · simpa [exec] using h2
    · simpa [exec, cov] using h3
  | delete Q =>
    obtain ⟨hQ, hU, hR, hP⟩ := ho
    refine ⟨?_, ?_, ?_⟩
    · intro Q' hQ'
      simp only [exec, Finset.mem_erase] at hQ'
      exact h1 Q' hQ'.2
    · intro Q' hQ'
      simp only [exec, Finset.mem_erase] at hQ'
      exact h2 Q' hQ'.2
    · intro x hx
      simp only [exec] at hx ⊢
      obtain ⟨Q', hQ', hc, hS⟩ := h3 x hx
      have hq : Q' ≠ Q := by
        rintro rfl
        rw [mem_cov, hU, hR] at hc; simp at hc
      exact ⟨Q', Finset.mem_erase.2 ⟨hq, hQ'⟩, hc, hS⟩

theorem inv_update {ce : Fin inst.u → Fin inst.m} (hce : inst.IsCheapest ce) {s : State inst}
    (h : Inv s) (x : Upd inst.u) : Inv (applyUpdate inst ce s x) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases x with
  | ins e =>
    have hfresh : ∀ Q ∈ s.copies, Q ≠ (s.next, ce e) := fun Q hQ hEq => by
      have := h1 Q hQ; rw [hEq] at this; simp at this
    refine ⟨?_, ?_, ?_⟩
    · intro Q hQ
      simp only [applyUpdate, Finset.mem_insert] at hQ ⊢
      rcases hQ with rfl | hQ
      · simp
      · have := h1 Q hQ; omega
    · intro Q hQ
      simp only [applyUpdate, Finset.mem_insert] at hQ ⊢
      rcases hQ with rfl | hQ
      · simp
      · rw [Function.update_of_ne (hfresh Q hQ)]; exact h2 Q hQ
    · intro x hx
      simp only [applyUpdate, Finset.mem_insert] at hx
      by_cases hxe : x = e
      · subst hxe
        refine ⟨(s.next, ce x), ?_, ?_, (hce x).1⟩
        · simp [applyUpdate]
        rw [mem_cov]; left; simp [applyUpdate]
      · have hx' : x ∈ s.active := by tauto
        obtain ⟨Q, hQ, hc, hS⟩ := h3 x hx'
        refine ⟨Q, ?_, ?_, hS⟩
        · simp [applyUpdate, hQ]
        · rw [mem_cov] at hc ⊢
          simp only [applyUpdate, Function.update_of_ne (hfresh Q hQ)]
          exact hc
  | del e =>
    refine ⟨?_, ?_, ?_⟩
    · simpa [applyUpdate] using h1
    · intro Q hQ
      simp only [applyUpdate] at hQ ⊢
      exact (Finset.erase_subset _ _).trans (h2 Q hQ)
    · intro x hx
      simp only [applyUpdate, Finset.mem_erase] at hx ⊢
      obtain ⟨Q, hQ, hc, hS⟩ := h3 x hx.2
      refine ⟨Q, hQ, ?_, hS⟩
      rw [mem_cov] at hc ⊢
      rcases hc with hc | hc
      · left; exact Finset.mem_erase.2 ⟨hx.1, hc⟩
      · right; exact Finset.mem_erase.2 ⟨hx.1, hc⟩

theorem inv_phase {N : ℕ} {s : State inst} {b : ℝ} {ops : List (Op inst)} {s' : State inst}
    {b' : ℝ} (h : Phase inst N s b ops s' b') (hs : Inv s) : Inv s' := by
  induction h with
  | refl s b => exact hs
  | step hsel hch hrest ih => exact ih (inv_exec hs hsel.1)

theorem inv_run {N : ℕ} {ce : Fin inst.u → Fin inst.m} (hce : inst.IsCheapest ce)
    {σ : List (Upd inst.u)} {bs : ℕ → State inst} (hr : IsRun inst N ce σ bs) :
    ∀ t ≤ σ.length, Inv (bs t) := by
  intro t
  induction t with
  | zero => intro _; rw [hr.1]; exact inv_init
  | succ t ih =>
    intro ht
    have h0 := ih (by omega)
    obtain ⟨-, ops, b, hph, -⟩ := hr.2 t (by omega)
    exact inv_phase hph (inv_update hce h0 _)

theorem inv_state {N : ℕ} {ce : Fin inst.u → Fin inst.m} (hce : inst.IsCheapest ce)
    {s : State inst} {b : ℝ} (hs : IsState inst N ce s b) : Inv s := by
  rcases hs with ⟨rfl, -⟩ | ⟨s₀, x, ops, ⟨σ, bs, hr, hbs⟩, -, hph⟩
  · exact inv_init
  · have := inv_run hce hr σ.length le_rfl
    rw [hbs] at this
    exact inv_phase hph (inv_update hce this x)

end DynSetCover.Dev.Cov

namespace DynSetCover

open Dev.Cov in
theorem chk_coverage (inst : Instance) (N : ℕ) (hN : 2 ≤ N) (ce : Fin inst.u → Fin inst.m)
    (hce : inst.IsCheapest ce) (s : State inst) (b : ℝ) (hs : IsState inst N ce s b) :
    (∀ e ∈ s.active, ∃ Q ∈ s.copies, e ∈ cov inst s Q ∧ e ∈ inst.S Q.2) ∧
    inst.Covers (physCover inst s) s.active := by
  have h := (inv_state hce hs).2.2
  refine ⟨h, ?_⟩
  intro e he
  obtain ⟨Q, hQ, -, hS⟩ := h e he
  exact ⟨Q.2, Finset.mem_image.2 ⟨Q, hQ, rfl⟩, hS⟩

end DynSetCover
end

theorem solution : type_of% @DynSetCover.chk_coverage := @DynSetCover.chk_coverage
