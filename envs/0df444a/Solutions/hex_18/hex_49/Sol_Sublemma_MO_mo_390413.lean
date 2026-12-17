-- Prove2me | solution 1 for Sublemma.MO.mo_390413
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:46:41.472095+00:00
-- url     : https://prove2.me/submissions/345cf4fa-91bb-422b-92da-0863379feacc

import Mathlib
import Definitions.hex_dc.hex_a9.Def_Sublemma_Rem_mo_390413

set_option autoImplicit false

open Problem
open Classical

/-!
# The number of pairings with pairwise distinct differences is odd

The reflection `a ↦ 2m - 1 - a` (`Fin.rev`) acts on pairs and on sets of pairs (`flipM`).

* It preserves the differences of pairs (`pairDiff_map`), so it maps distinct-difference pairings
  to distinct-difference pairings (`flip_ddp`), and it is an involution (`flip_flip`).
* If a pairing `M` is fixed, then for every pair `p` of `M` the reflected pair lies in `M` and has
  the same difference, so it is `p` itself; since the reflection has no fixed element, `p` is
  `{a, 2m - 1 - a}`. Hence `M` is the set `M0` of all these pairs (`fixed_eq`).
* `M0` is a distinct-difference pairing fixed by the reflection (`M0_ddp`, `M0_fixed`).

So the pairings other than `M0` come in pairs `{M, flipM M}`, and the total number is odd.
-/

namespace OMA.B390413

open Problem

variable {m : ℕ}

theorem pairDiff_mk (n : ℕ) (a b : Fin n) :
    pairDiff n s(a, b) = ((a : ℤ) - (b : ℤ)).natAbs := rfl

theorem rev_ne (a : Fin (2 * m)) : Fin.rev a ≠ a := by
  intro h
  have h1 := congrArg Fin.val h
  rw [Fin.val_rev] at h1
  have h2 := a.isLt
  omega

theorem pairDiff_map (p : Sym2 (Fin (2 * m))) :
    pairDiff (2 * m) (Sym2.map Fin.rev p) = pairDiff (2 * m) p := by
  induction p using Sym2.ind with
  | _ a b =>
    rw [Sym2.map_mk, pairDiff_mk, pairDiff_mk, Fin.val_rev, Fin.val_rev]
    have h1 := a.isLt
    have h2 := b.isLt
    omega

theorem map_map_rev (p : Sym2 (Fin (2 * m))) : Sym2.map Fin.rev (Sym2.map Fin.rev p) = p := by
  induction p using Sym2.ind with
  | _ a b => rw [Sym2.map_mk, Sym2.map_mk, Fin.rev_rev, Fin.rev_rev]

theorem mem_map_rev (x : Fin (2 * m)) (p : Sym2 (Fin (2 * m))) :
    x ∈ Sym2.map Fin.rev p ↔ Fin.rev x ∈ p := by
  induction p using Sym2.ind with
  | _ a b =>
    rw [Sym2.map_mk, Sym2.mem_iff, Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · left
        rw [h, Fin.rev_rev]
      · right
        rw [h, Fin.rev_rev]
    · rintro (h | h)
      · left
        rw [← h, Fin.rev_rev]
      · right
        rw [← h, Fin.rev_rev]

/-- The reflection acting on sets of pairs. -/
def flipM (M : Finset (Sym2 (Fin (2 * m)))) : Finset (Sym2 (Fin (2 * m))) :=
  M.image (Sym2.map Fin.rev)

theorem mem_flip (M : Finset (Sym2 (Fin (2 * m)))) (p : Sym2 (Fin (2 * m))) :
    p ∈ flipM M ↔ Sym2.map Fin.rev p ∈ M := by
  unfold flipM
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [map_map_rev]
    exact hq
  · intro h
    exact ⟨_, h, map_map_rev p⟩

theorem flip_flip (M : Finset (Sym2 (Fin (2 * m)))) : flipM (flipM M) = M := by
  ext p
  rw [mem_flip, mem_flip, map_map_rev]

theorem flip_ddp (M : Finset (Sym2 (Fin (2 * m)))) (h : IsDistinctDiffPairing (2 * m) M) :
    IsDistinctDiffPairing (2 * m) (flipM M) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hd
    rw [mem_flip] at hp
    exact h1 _ hp ((Sym2.isDiag_map Fin.rev_injective).mpr hd)
  · intro x
    obtain ⟨q, ⟨hq, hxq⟩, huniq⟩ := h2 (Fin.rev x)
    refine ⟨Sym2.map Fin.rev q, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_flip, map_map_rev]
      exact hq
    · rw [mem_map_rev]
      exact hxq
    · rintro p' ⟨hp', hx'⟩
      rw [mem_flip] at hp'
      have hmem : Fin.rev x ∈ Sym2.map Fin.rev p' := by
        rw [mem_map_rev, Fin.rev_rev]
        exact hx'
      have h4 := huniq (Sym2.map Fin.rev p') ⟨hp', hmem⟩
      rw [← h4, map_map_rev]
  · intro p hp q hq hne
    rw [mem_flip] at hp hq
    have hne' : Sym2.map Fin.rev p ≠ Sym2.map Fin.rev q := by
      intro h
      apply hne
      have h5 := congrArg (Sym2.map Fin.rev) h
      rw [map_map_rev, map_map_rev] at h5
      exact h5
    have h6 := h3 _ hp _ hq hne'
    rw [pairDiff_map, pairDiff_map] at h6
    exact h6

/-- The pairing `{a, 2m - 1 - a}`. -/
def M0 (m : ℕ) : Finset (Sym2 (Fin (2 * m))) :=
  Finset.univ.image (fun a => s(a, Fin.rev a))

theorem mem_M0 (p : Sym2 (Fin (2 * m))) : p ∈ M0 m ↔ ∃ a, s(a, Fin.rev a) = p := by
  unfold M0
  simp

theorem fixed_eq (M : Finset (Sym2 (Fin (2 * m)))) (h : IsDistinctDiffPairing (2 * m) M)
    (hf : flipM M = M) : M = M0 m := by
  obtain ⟨h1, h2, h3⟩ := h
  have key : ∀ p ∈ M, ∃ a, p = s(a, Fin.rev a) := by
    intro p hp
    have hRp : Sym2.map Fin.rev p ∈ M := by
      rw [← mem_flip, hf]
      exact hp
    have heq : Sym2.map Fin.rev p = p := by
      by_contra hne
      exact h3 _ hRp _ hp hne (pairDiff_map p)
    clear hRp hp
    induction p using Sym2.ind with
    | _ a b =>
      rw [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h (rev_ne a)
      · exact ⟨a, by rw [h]⟩
  ext p
  rw [mem_M0]
  constructor
  · intro hp
    obtain ⟨a, rfl⟩ := key p hp
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨q, ⟨hq, haq⟩, _⟩ := h2 a
    obtain ⟨c, rfl⟩ := key q hq
    rw [Sym2.mem_iff] at haq
    rcases haq with h | h
    · rw [h]
      exact hq
    · rw [h, Fin.rev_rev, Sym2.eq_swap]
      exact hq

theorem M0_ddp : IsDistinctDiffPairing (2 * m) (M0 m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hd
    obtain ⟨a, rfl⟩ := (mem_M0 p).mp hp
    rw [Sym2.mk_isDiag_iff] at hd
    exact rev_ne a hd.symm
  · intro x
    refine ⟨s(x, Fin.rev x), ⟨(mem_M0 _).mpr ⟨x, rfl⟩, Sym2.mem_mk_left _ _⟩, ?_⟩
    rintro p ⟨hp, hx⟩
    obtain ⟨a, rfl⟩ := (mem_M0 p).mp hp
    rw [Sym2.mem_iff] at hx
    rcases hx with h | h
    · rw [h]
    · rw [h, Fin.rev_rev, Sym2.eq_swap]
  · intro p hp q hq hne hdiff
    obtain ⟨a, rfl⟩ := (mem_M0 p).mp hp
    obtain ⟨b, rfl⟩ := (mem_M0 q).mp hq
    apply hne
    rw [pairDiff_mk, pairDiff_mk, Fin.val_rev, Fin.val_rev] at hdiff
    have ha := a.isLt
    have hb := b.isLt
    have hcases : (a : ℕ) = b ∨ (a : ℕ) + b + 1 = 2 * m := by omega
    rcases hcases with h | h
    · have hab : a = b := Fin.ext h
      rw [hab]
    · have hba : b = Fin.rev a := Fin.ext (by rw [Fin.val_rev]; omega)
      rw [hba, Fin.rev_rev, Sym2.eq_swap]

theorem M0_fixed : flipM (M0 m) = M0 m := by
  ext p
  rw [mem_flip, mem_M0, mem_M0]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨Fin.rev a, ?_⟩
    have h := congrArg (Sym2.map Fin.rev) ha
    rw [map_map_rev, Sym2.map_mk] at h
    exact h
  · rintro ⟨a, rfl⟩
    exact ⟨Fin.rev a, by rw [Sym2.map_mk]⟩

theorem odd_card (S : Finset (Finset (Sym2 (Fin (2 * m)))))
    (hS : ∀ M, M ∈ S ↔ IsDistinctDiffPairing (2 * m) M) : Odd S.card := by
  classical
  have h0 : M0 m ∈ S := (hS _).mpr M0_ddp
  have hsum : ∑ _M ∈ S.erase (M0 m), (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun M _ => flipM M) ?_ ?_ ?_ ?_
    · intro M _
      decide
    · intro M hM _ hfix
      rw [Finset.mem_erase] at hM
      exact hM.1 (fixed_eq M ((hS M).mp hM.2) hfix)
    · intro M hM
      rw [Finset.mem_erase] at hM ⊢
      refine ⟨?_, (hS _).mpr (flip_ddp M ((hS M).mp hM.2))⟩
      intro h
      apply hM.1
      have h2 := congrArg flipM h
      rw [flip_flip, M0_fixed] at h2
      exact h2
    · intro M _
      exact flip_flip M
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have heven : Even (S.erase (M0 m)).card := ZMod.natCast_eq_zero_iff_even.mp hsum
  rw [← Finset.card_erase_add_one h0]
  exact heven.add_one

end OMA.B390413

open Problem OMA.B390413 in
theorem solution : ∀ m : ℕ, Odd (T m) := by
  intro m
  unfold T
  exact odd_card _ (fun M => by simp)
