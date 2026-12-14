-- Prove2me | Definitions.hex_3a.hex_fa.Def_DSubmissionMultiscaleAmbient2
-- name    : DSubmissionMultiscaleAmbient2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:51:05.024979+00:00
-- url     : https://prove2.me/theorems/3afabc33-a746-59f4-9493-2fd3d7929449
-- title:
--   D module Submission.Multiscale.Ambient
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_c9.hex_21.Def_DSubmissionMultiscaleLabels2

set_option autoImplicit false

/-! # The indicator geometry and explicit label frames

Labels embed in `F₂^Sym` by their indicators, where `Sym` is the set of all
(position, letter) symbols and the form is the standard dot product. For odd
`L` the pairing of two labels is `1 + dist`.

A physical column has a query slot, one *out* slot `(p, y)` for each position
and each nonzero letter `y`, and one *inside* slot for each position other
than `p₀`. The primal frame of `v` sends the query slot to `1_v`, the out slot
`(p, y)` to the unit of the letter `v_p + y`, and the inside slot `p` to
`e(p, v_p) + e(p₀, v_p₀)`. The dual frame agrees except that the inside slot
`p` goes to `1_v + e(p, v_p)`. The two frames are dual for the dot product.

The multiscale construction is from the balanced-cover note in Joseph Bebel's
Fourier repository; the frame-and-chart routing is
OpenAI's finite-Fourier construction. -/

namespace Multiscale
open OAI.PowerSaving.Binary Finset

namespace Shape
variable (S : Shape)

/-- Symbols: a position together with a letter there. -/
abbrev Sym := Σ p : Fin S.L, S.Letter p

/-- Indicator of a label. -/
def ind (v : S.Label) : Space S.Sym := fun s => if v s.1 = s.2 then 1 else 0

/-- Unit vector of a symbol. -/
def unit (s : S.Sym) : Space S.Sym := eu s

theorem dot_ind_ind (v w : S.Label) :
    dot (S.ind v) (S.ind w) = ((univ.filter fun p => v p = w p).card : F) := by
  unfold dot ind
  rw [Fintype.sum_sigma]
  have h (p : Fin S.L) : (∑ x : S.Letter p, (if v p = x then (1 : F) else 0) *
      (if w p = x then 1 else 0)) = if v p = w p then 1 else 0 := by
    rw [sum_eq_single (v p)]
    · simp only [if_true, one_mul]; by_cases hp : v p = w p <;> simp [hp, eq_comm]
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  simp_rw [h]
  rw [sum_boole]

/-- The pairing of two labels is `1 + dist` when `L` is odd. -/
theorem pairing (hL : Odd S.L) (v w : S.Label) :
    dot (S.ind v) (S.ind w) = 1 + ((S.diff v w).card : F) := by
  rw [dot_ind_ind]
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin S.L)))
    (fun p => v p = w p)
  have hd : (univ.filter fun p => ¬ v p = w p) = S.diff v w := rfl
  rw [hd, card_univ, Fintype.card_fin] at hsplit
  have hcast : (((univ.filter fun p => v p = w p).card : ℕ) : F) + ((S.diff v w).card : F) =
      (S.L : F) := by rw [← Nat.cast_add, hsplit]
  obtain ⟨t, ht⟩ := hL
  have hLF : (S.L : F) = 1 := by
    rw [ht]; push_cast; rw [show (2 : F) = 0 from rfl]; simp
  rw [hLF] at hcast
  have := congrArg (· + ((S.diff v w).card : F)) hcast
  simp only [add_assoc, cancel, add_zero] at this
  rw [this]

/-! ## Physical slots and the two frames -/

abbrev OutSlot := Σ p : Fin S.L, {y : S.Letter p // y ≠ 0}
abbrev InSlot := {p : Fin S.L // p ≠ S.p₀}
abbrev Aux := S.OutSlot ⊕ S.InSlot
/-- One half-column of the active coordinates: the query slot and the aux slots. -/
abbrev Act := Unit ⊕ S.Aux

/-- Image of a single slot under the primal frame of `v`. -/
def primalSlot (v : S.Label) : S.Act → Space S.Sym
  | .inl _ => S.ind v
  | .inr (.inl ⟨p, y⟩) => S.unit ⟨p, v p + y.1⟩
  | .inr (.inr p) => S.unit ⟨p.1, v p.1⟩ + S.unit ⟨S.p₀, v S.p₀⟩

/-- Image of a single slot under the dual frame of `v`. -/
def dualSlot (v : S.Label) : S.Act → Space S.Sym
  | .inl _ => S.ind v
  | .inr (.inl ⟨p, y⟩) => S.unit ⟨p, v p + y.1⟩
  | .inr (.inr p) => S.ind v + S.unit ⟨p.1, v p.1⟩

/-- The primal frame as a linear map on a half-column. -/
def primal (v : S.Label) (x : Space S.Act) : Space S.Sym := ∑ a, x a • S.primalSlot v a
def dual (v : S.Label) (x : Space S.Act) : Space S.Sym := ∑ a, x a • S.dualSlot v a

theorem dot_unit_unit (s t : S.Sym) : dot (S.unit s) (S.unit t) = if s = t then 1 else 0 := by
  unfold unit; rw [dot_eu_left]; simp only [eu]; by_cases h : s = t <;> simp [h, eq_comm]

theorem sym_eq_iff {p : Fin S.L} (a b : S.Letter p) :
    (⟨p, a⟩ : S.Sym) = ⟨p, b⟩ ↔ a = b := by simp

theorem sym_ne_of_fst {s t : S.Sym} (h : s.1 ≠ t.1) : s ≠ t := fun e => h (congrArg Sigma.fst e)

theorem add_ne_self {α : Type} (x y : Space α) (hy : y ≠ 0) : x + y ≠ x := by
  intro h; apply hy; simpa using h

theorem dot_unit_ind (s : S.Sym) (v : S.Label) :
    dot (S.unit s) (S.ind v) = if v s.1 = s.2 then 1 else 0 := by
  unfold unit; rw [dot_eu_left]; rfl

theorem dot_ind_self (hL : Odd S.L) (v : S.Label) : dot (S.ind v) (S.ind v) = 1 := by
  rw [S.pairing hL, S.diff_self]; simp

/-- The slot images are dual bases. -/
theorem slot_dual (hL : Odd S.L) (v : S.Label) (a b : S.Act) :
    dot (S.primalSlot v a) (S.dualSlot v b) = if a = b then 1 else 0 := by
  have hself := S.dot_ind_self hL v
  have hout (p : Fin S.L) (y : S.Letter p) (hy : y ≠ 0) :
      dot (S.unit ⟨p, v p + y⟩) (S.ind v) = 0 := by
    rw [S.dot_unit_ind]
    rw [if_neg (add_ne_self (v p) y hy).symm]
  have hout' (p : Fin S.L) (y : S.Letter p) (hy : y ≠ 0) :
      dot (S.ind v) (S.unit ⟨p, v p + y⟩) = 0 := by rw [dot_symm]; exact hout p y hy
  have hin (p : Fin S.L) : dot (S.unit ⟨p, v p⟩) (S.ind v) = 1 := by
    rw [S.dot_unit_ind]; simp
  have hin' (p : Fin S.L) : dot (S.ind v) (S.unit ⟨p, v p⟩) = 1 := by rw [dot_symm]; exact hin p
  have hoi (p p' : Fin S.L) (y : S.Letter p) (hy : y ≠ 0) :
      (⟨p, v p + y⟩ : S.Sym) ≠ ⟨p', v p'⟩ := by
    intro h
    have h1 : p = p' := congrArg Sigma.fst h
    subst h1
    exact add_ne_self (v p) y hy ((S.sym_eq_iff _ _).1 h)
  rcases a with _ | ⟨p, y⟩ | p <;> rcases b with _ | ⟨p', y'⟩ | p'
  · simpa [primalSlot, dualSlot] using hself
  · simp only [primalSlot, dualSlot, reduceCtorEq, if_false]
    exact hout' p' y'.1 y'.2
  · simp only [primalSlot, dualSlot, reduceCtorEq, if_false, dot_add_right]
    rw [hself, hin']; exact cancel 1
  · simp only [primalSlot, dualSlot, reduceCtorEq, if_false]
    exact hout p y.1 y.2
  · simp only [primalSlot, dualSlot, S.dot_unit_unit]
    by_cases hp : p = p'
    · subst hp
      by_cases hy : y = y'
      · subst hy; simp
      · have : v p + y.1 ≠ v p + y'.1 := by
          intro h; apply hy; apply Subtype.ext
          simpa using h
        simp [this, hy]
    · simp [hp]
  · simp only [primalSlot, dualSlot, dot_add_right, S.dot_unit_unit]
    rw [hout p y.1 y.2, zero_add]
    simp [hoi p p'.1 y.1 y.2]
  · simp only [primalSlot, dualSlot, dot_add_left]
    rw [hin, hin]; simp
  · simp only [primalSlot, dualSlot, dot_add_left, S.dot_unit_unit]
    simp [(hoi p' p.1 y'.1 y'.2).symm, (hoi p' S.p₀ y'.1 y'.2).symm]
  · simp only [primalSlot, dualSlot, dot_add_left, dot_add_right, S.dot_unit_unit]
    rw [hin, hin]
    have hp0 : (⟨S.p₀, v S.p₀⟩ : S.Sym) ≠ ⟨p'.1, v p'.1⟩ :=
      S.sym_ne_of_fst (fun h => p'.2 h.symm)
    by_cases hp : p = p'
    · subst hp; simp [hp0]
    · have hne : (⟨p.1, v p.1⟩ : S.Sym) ≠ ⟨p'.1, v p'.1⟩ :=
        S.sym_ne_of_fst (fun h => hp (Subtype.ext h))
      simp [hne, hp0, hp]

/-- The frames are dual: they carry the half-column dot product to the ambient one. -/
theorem frame_dual (hL : Odd S.L) (v : S.Label) (x y : Space S.Act) :
    dot (S.primal v x) (S.dual v y) = dot x y := by
  unfold primal dual
  rw [dot_sum]
  have hl (b : S.Act) : dot (∑ a, x a • S.primalSlot v a) (y b • S.dualSlot v b) =
      y b * x b := by
    rw [dot_smul_right, dot_symm, dot_sum]
    simp_rw [dot_smul_right, dot_symm (S.dualSlot v b), S.slot_dual hL v]
    rw [sum_eq_single b]
    · simp
    · intro a _ hab; simp [hab]
    · simp
  simp_rw [hl]
  unfold dot
  exact sum_congr rfl fun b _ => mul_comm _ _

end Shape
end Multiscale


