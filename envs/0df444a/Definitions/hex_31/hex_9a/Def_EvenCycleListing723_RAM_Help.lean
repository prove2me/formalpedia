-- Prove2me | Definitions.hex_31.hex_9a.Def_EvenCycleListing723_RAM_Help
-- name    : EvenCycleListing723_RAM_Help
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:32:41.960453+00:00
-- url     : https://prove2.me/theorems/319acf8b-3a34-526e-9868-0e48ccb65f50
-- title:
--   Helper lemmas for procedure proofs
-- statement:
--   Bounds of locals after updates, preservation of memory bounds by stores, array reads after stores.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_7b.hex_fd.Def_EvenCycleListing723_RAM_Call

set_option autoImplicit false

/-! # Small helper lemmas for procedure proofs -/

namespace ECL
open Light

theorem locs_update {B : ℤ} {l : ℕ → ℤ} (hl : ∀ x, 0 ≤ l x ∧ l x ≤ B) (y : ℕ) {v : ℤ}
    (hv0 : 0 ≤ v) (hvB : v ≤ B) : ∀ x, 0 ≤ Function.update l y v x ∧ Function.update l y v x ≤ B := by
  intro x
  simp only [Function.update_apply]
  split_ifs
  · exact ⟨hv0, hvB⟩
  · exact hl x

theorem Std.store {c : Ctx} {m : ℕ → ℤ} (h : Std c m) {r i : ℕ} {v : ℤ} (hv0 : 0 ≤ v) (hvB : v ≤ c.B) :
    Std c (Function.update m (cell c.n r i) v) := by
  refine ⟨fun a => ?_, ?_⟩
  · simp only [Function.update_apply]
    split_ifs
    · exact ⟨hv0, hvB⟩
    · exact h.1 a
  · rw [Function.update_of_ne (by unfold cell; omega)]; exact h.2

theorem ar_update_same {n r i : ℕ} (m : ℕ → ℤ) (v : ℤ) :
    ar n (Function.update m (cell n r i) v) r i = v := by
  simp [ar]

theorem ar_update_ne {n r r' i j : ℕ} (hr : r < 20) (hr' : r' < 20) (m : ℕ → ℤ) (v : ℤ)
    (h : r' ≠ r ∨ j ≠ i) : ar n (Function.update m (cell n r i) v) r' j = ar n m r' j := by
  simp only [ar]
  rw [Function.update_of_ne]
  intro he
  have := cell_inj hr' hr he
  omega

theorem frame_nil (x : ℕ) : frame [] x = 0 := rfl
theorem frame_zero (x : ℕ) : frame [0] x = 0 := by
  rcases x with _ | x <;> rfl
@[simp] theorem frame_cons_zero (a : ℤ) (args : List ℤ) : frame (a :: args) 0 = a := rfl
@[simp] theorem frame_cons_succ (a : ℤ) (args : List ℤ) (i : ℕ) :
    frame (a :: args) (i + 1) = frame args i := rfl

theorem Ctx.small_word (c : Ctx) {v : ℤ} (hv : v ≤ c.B) : v ≤ c.lim.word := by
  have := c.B4; have := c.B_ge; omega

end ECL


