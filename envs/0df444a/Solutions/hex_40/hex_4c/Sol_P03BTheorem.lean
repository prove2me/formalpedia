-- Prove2me | solution 1 for P03BTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T00:00:12.597169+00:00
-- url     : https://prove2.me/submissions/caaf3bc5-0fc0-4020-9937-8cd646679516

import Definitions.hex_7b.hex_8f.Def_P03BResult
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OrderedPieces
open Finset
variable {q n : ℕ}
private def crossing (owner : ℕ → Fin q) (r p : ℕ) :=
  ∃ j, j < r ∧ owner (p*r+j) ≠ owner (p*r)

private theorem crossings (owner : ℕ → Fin q) (hm : Monotone owner) (r t : ℕ) :
    letI := Classical.propDecidable
    ((range t).filter (crossing owner r)).card ≤ q-1 := by
  classical
  let A := (range t).filter (crossing owner r)
  let g := fun p => (owner (p*r)).val
  have lt (p) (hp : p ∈ A) : g p + 1 < q ∧ ∀ m, p < m → g p < g m := by
    obtain ⟨j,hj,e⟩ := (mem_filter.mp hp).2
    have w := hm (Nat.le_add_right (p*r) j)
    have h : (owner (p*r)).val < (owner (p*r+j)).val := lt_of_le_of_ne w (fun v => e (Fin.ext v.symm))
    refine ⟨lt_of_le_of_lt h (owner (p*r+j)).isLt,?_⟩
    intro m hpm
    have b := Nat.mul_le_mul_right r (show p+1≤m by omega)
    rw [Nat.add_mul,one_mul] at b
    exact lt_of_lt_of_le h (hm (by omega : p*r+j ≤ m*r))
  have inj : Set.InjOn g A := by
    intro x hx y hy he
    rcases lt_trichotomy x y with h|h|h
    · exact ((lt x hx).2 _ h).ne he |>.elim
    · exact h
    · exact ((lt y hy).2 _ h).ne he.symm |>.elim
  have b : A.image g ⊆ range (q-1) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    have h := (lt p hp).1
    exact mem_range.mpr (by omega)
  exact (card_image_of_injOn inj).symm.le.trans ((card_le_card b).trans_eq (card_range _))

private theorem stable (o : ℕ → Fin q) (p d : ℕ) (b : Fin 2) (pos : 0<d) (h : ¬crossing o (d*2) p) :
    ¬crossing o d (p*2+b.val) ∧ o ((p*2+b.val)*d) = o (p*(d*2)) := by
  have e (j) (hj : j < d) : o ((p*2+b.val)*d+j) = o (p*(d*2)) := by
    have small : b.val*d+j<d*2 := by have := Nat.mul_le_mul_right d (show b.val≤1 by omega);omega
    rw [show (p*2+b.val)*d+j = p*(d*2)+(b.val*d+j) by ring]
    exact not_ne_iff.mp fun ne => h ⟨_,small,ne⟩
  have v := e 0 pos
  rw [Nat.add_zero] at v
  exact ⟨fun ⟨j,hj,ne⟩ => ne ((e j hj).trans v.symm),v⟩

private theorem build (n q : ℕ) : Composition n q := by
  classical
  intro W o f hm hf
  choose s hs using hf
  choose T out tr using hs
  let row := fun k => 2^(n-k)
  let S : ℕ → ℕ → Combined W := fun k p =>
    if crossing o (row k) p then .inl p else
      .inr ⟨o (p * row k),s (o (p * row k)) k p⟩
  let advance : ℕ → Combined W → Fin 2 → Combined W := fun k l b =>
    match l with
    | .inl p => S (k+1) (p*2+b.val)
    | .inr ⟨i,v⟩ => .inr ⟨i,T i k v b⟩
  let finish : Combined W → Bool := fun l =>
    match l with
    | .inl _ => false
    | .inr ⟨i,v⟩ => out i v
  refine ⟨S,⟨advance,finish,?_,?_⟩,?_⟩
  · intro k hk p hp b
    by_cases h : crossing o (row k) p
    · rw [show S k p = .inl p from if_pos h]
    have hrow : row k = row (k+1)*2 := by
      unfold row;rw [show n-k=n-(k+1)+1 by omega,pow_succ]
    have u := stable o p (row (k+1)) b (by unfold row;positivity) (hrow ▸ h)
    rw [←hrow] at u
    simp only [S,if_neg h,if_neg u.1,advance,(tr _).1 k hk p hp b]
    exact congrArg (fun i => (Sum.inr ⟨i,s i (k+1) (p*2+b.val)⟩ : Combined W)) u.2.symm
  · intro p hp
    have h : ¬crossing o (row n) p := by
      rintro ⟨j,hj,bad⟩
      have g : j=0 := by simpa [row] using hj
      simp [g] at bad
    simp only [S,if_neg h,finish]
    have e : o (p * row n) = o p := by simp [row]
    exact (congrArg (fun i => out i (s i n p)) e).trans ((tr (o p)).2 p hp)
  · intro k _
    let A := (range (2^k)).filter (crossing o (row k))
    let B := (univ : Finset (Σ i, Fin (W i)))
    have sub : (range (2^k)).image (S k) ⊆ A.disjSum B := by
      intro z hz;obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      by_cases h : crossing o (row k) p
      · simp [S,h,A,hp]
      · simp [S,h,B]
    refine (card_le_card sub).trans ?_
    rw [card_disjSum]
    exact Nat.add_le_add (crossings o hm _ _) (by simp [B,Fintype.card_sigma])
end OrderedPieces

theorem solution : ∀ n q : ℕ, OrderedPieces.Composition n q := by
  exact OrderedPieces.build
