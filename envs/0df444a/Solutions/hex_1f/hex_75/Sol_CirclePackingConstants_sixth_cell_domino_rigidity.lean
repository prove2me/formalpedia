-- Prove2me | solution 1 for CirclePackingConstants.sixth_cell_domino_rigidity
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T06:48:56.209927+00:00
-- url     : https://prove2.me/submissions/0739791c-3849-4569-b38d-f15f68f44b43

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CirclePackingDoubledDomino

abbrev Point := ℤ × ℤ

def Apart (p q : Point) : Prop :=
  (1536 : ℤ)^2 < (|p.1 - q.1| + 1)^2 + (|p.2 - q.2| + 1)^2

private theorem projection {dx dy a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (1536 : ℤ)^2 < (|dx|+1)^2 + (|dy|+1)^2)
    (bound : |dy| ≤ b) (cert : a^2 + (b+1)^2 ≤ 1536^2) : a ≤ |dx| := by
  by_contra! bad
  have xx : |dx|+1 ≤ a := by omega
  have yy : |dy|+1 ≤ b+1 := by omega
  have lx := pow_le_pow_left₀ (show 0 ≤ |dx|+1 by positivity) xx 2
  have ly := pow_le_pow_left₀ (show 0 ≤ |dy|+1 by positivity) yy 2
  linarith

private theorem opposite {a b : ℤ} (ha : 0≤ a ∧ a≤1280) (hb : 0≤ b ∧ b≤1280)
    (h : 1267 ≤ |a-b|) : (a≤13 ∧ 1267≤ b) ∨ (1267≤ a ∧ b≤13) := by
  by_cases d : a≤ b
  · rw [abs_of_nonpos (by omega : a-b≤0)] at h
    omega
  · rw [abs_of_nonneg (by omega : 0≤ a-b)] at h
    omega

def Alternates (s : Fin 4 → Point) : Prop :=
  ((s 0).2 ≤ 13 ∧ 1267 ≤ (s 1).2 ∧ (s 2).2 ≤ 13 ∧ 1267 ≤ (s 3).2) ∨
  (1267 ≤ (s 0).2 ∧ (s 1).2 ≤ 13 ∧ 1267 ≤ (s 2).2 ∧ (s 3).2 ≤ 13)

theorem bands_sorted (s : Fin 4 → Point) (ordered : Monotone fun i => (s i).1)
    (box : ∀ i, 0≤ (s i).1 ∧ (s i).1≤2560 ∧ 0≤ (s i).2 ∧ (s i).2≤1280)
    (far : ∀ i j, i≠j → Apart (s i) (s j)) :
    (∀ i, 847*(i.val:ℤ) ≤ (s i).1 ∧ (s i).1 ≤ 847*(i.val:ℤ)+19) ∧ Alternates s := by
  have gap (i j : Fin 4) (lt : i< j) : (s i).1+847 ≤ (s j).1 := by
    have hh := far i j lt.ne
    have h₁ := box i
    have h₂ := box j
    have yd : |(s i).2-(s j).2|≤1280 := abs_le.mpr ⟨by omega,by omega⟩
    have g := projection (a:=847) (by decide) (by decide) hh yd (by decide)
    have o : (s i).1 ≤ (s j).1 := ordered lt.le
    rw [abs_of_nonpos (by omega : (s i).1-(s j).1≤0)] at g
    omega
  have g₁ := gap 0 1 (by decide)
  have g₂ := gap 1 2 (by decide)
  have g₃ := gap 2 3 (by decide)
  obtain ⟨xl,_,_,_⟩ := box 0
  obtain ⟨_,xr,_,_⟩ := box 3
  have narrow (i j : Fin 4) (ne : i≠j) (dx : |(s i).1-(s j).1|≤866) :
      ((s i).2≤13 ∧ 1267≤ (s j).2) ∨ (1267≤ (s i).2 ∧ (s j).2≤13) := by
    have hh := far i j ne
    unfold Apart at hh
    rw [add_comm] at hh
    exact opposite (box i).2.2 (box j).2.2
      (projection (a:=1267) (by decide) (by decide) hh dx (by decide))
  have a := narrow 0 1 (by decide) (abs_le.mpr ⟨by omega,by omega⟩)
  have b := narrow 1 2 (by decide) (abs_le.mpr ⟨by omega,by omega⟩)
  have c := narrow 2 3 (by decide) (abs_le.mpr ⟨by omega,by omega⟩)
  constructor
  · intro i
    have cases4 : ∀ k : Fin 4, k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by decide
    rcases cases4 i with rfl | rfl | rfl | rfl
    · change 0 ≤ (s 0).1 ∧ (s 0).1 ≤ 19
      omega
    · change 847 ≤ (s 1).1 ∧ (s 1).1 ≤ 866
      omega
    · change 1694 ≤ (s 2).1 ∧ (s 2).1 ≤ 1713
      omega
    · change 2541 ≤ (s 3).1 ∧ (s 3).1 ≤ 2560
      omega
  · unfold Alternates
    omega

theorem bands (p : Fin 4 → Point)
    (box : ∀ i, 0≤ (p i).1 ∧ (p i).1≤2560 ∧ 0≤ (p i).2 ∧ (p i).2≤1280)
    (far : ∀ i j, i≠j → Apart (p i) (p j)) :
    ∃ σ : Equiv.Perm (Fin 4),
      (∀ i, 847*(i.val:ℤ) ≤ (p (σ i)).1 ∧ (p (σ i)).1 ≤ 847*(i.val:ℤ)+19) ∧
      Alternates (p ∘ σ) := by
  let σ := Tuple.sort (fun i => (p i).1)
  exact ⟨σ,bands_sorted (p ∘ σ) (Tuple.monotone_sort (fun i : Fin 4 => (p i).1)) (fun i => box (σ i))
    (fun i j h => far (σ i) (σ j) (fun e => h (σ.injective e)))⟩

theorem narrow_side (p : Fin 4 → Point)
    (box : ∀ i, 0≤ (p i).1 ∧ (p i).1≤2560 ∧ 0≤ (p i).2 ∧ (p i).2≤1280)
    (far : ∀ i j, i≠j → Apart (p i) (p j)) (i : Fin 4) :
    (p i).2≤13 ∨ 1267≤ (p i).2 := by
  obtain ⟨σ,_,alts⟩ := bands p box far
  obtain ⟨k,rfl⟩ := σ.surjective i
  simp only [Alternates,Function.comp_apply] at alts
  have cases4 : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
  rcases cases4 k with rfl | rfl | rfl | rfl <;> omega

/-- Two four-point strips meeting at a right angle cannot share every point
    of the horizontal strip in their common sixth cell. -/
theorem no_elbow (p q : Fin 4 → Point)
    (hb : ∀ i, 0≤ (p i).1 ∧ (p i).1≤2560 ∧ 0≤ (p i).2 ∧ (p i).2≤1280)
    (vb : ∀ i, 0≤ (q i).1 ∧ (q i).1≤1280 ∧ 0≤ (q i).2 ∧ (q i).2≤2560)
    (hp : ∀ i j, i≠j → Apart (p i) (p j))
    (hq : ∀ i j, i≠j → Apart (q i) (q j))
    (common : ∀ i, (p i).1≤1280 → ∃ j, p i=q j) : False := by
  obtain ⟨σ,hx,_⟩ := bands p hb hp
  have band : 847 ≤ (p (σ 1)).1 ∧ (p (σ 1)).1 ≤ 866 := hx 1
  obtain ⟨j,eq⟩ := common (σ 1) (by omega)
  let flipped (i : Fin 4) : Point := ((q i).2,(q i).1)
  have bf (i : Fin 4) : 0≤ (flipped i).1 ∧ (flipped i).1≤2560 ∧ 0≤ (flipped i).2 ∧ (flipped i).2≤1280 :=
    ⟨(vb i).2.2.1,(vb i).2.2.2,(vb i).1,(vb i).2.1⟩
  have hf (i k : Fin 4) (ne : i≠k) : Apart (flipped i) (flipped k) := by
    simpa only [Apart,flipped,add_comm] using hq i k ne
  have narrow : (q j).1≤13 ∨ 1267≤ (q j).1 := narrow_side flipped bf hf j
  rw [eq] at band
  omega

end CirclePackingDoubledDomino

theorem solution :
    (∀ p : Fin 4 → ℤ × ℤ,
      (∀ i, 0≤ (p i).1 ∧ (p i).1≤2560 ∧ 0≤ (p i).2 ∧ (p i).2≤1280) →
      (∀ i j, i≠j → (1536:ℤ)^2 < (|(p i).1-(p j).1|+1)^2+(|(p i).2-(p j).2|+1)^2) →
      ∃ σ : Equiv.Perm (Fin 4),
        (∀ i, 847*(i.val:ℤ) ≤ (p (σ i)).1 ∧ (p (σ i)).1 ≤ 847*(i.val:ℤ)+19) ∧
        (((p (σ 0)).2≤13 ∧ 1267≤ (p (σ 1)).2 ∧ (p (σ 2)).2≤13 ∧ 1267≤ (p (σ 3)).2) ∨
         (1267≤ (p (σ 0)).2 ∧ (p (σ 1)).2≤13 ∧ 1267≤ (p (σ 2)).2 ∧ (p (σ 3)).2≤13))) ∧
    (∀ p q : Fin 4 → ℤ × ℤ,
      (∀ i, 0≤ (p i).1 ∧ (p i).1≤2560 ∧ 0≤ (p i).2 ∧ (p i).2≤1280) →
      (∀ i, 0≤ (q i).1 ∧ (q i).1≤1280 ∧ 0≤ (q i).2 ∧ (q i).2≤2560) →
      (∀ i j, i≠j → (1536:ℤ)^2 < (|(p i).1-(p j).1|+1)^2+(|(p i).2-(p j).2|+1)^2) →
      (∀ i j, i≠j → (1536:ℤ)^2 < (|(q i).1-(q j).1|+1)^2+(|(q i).2-(q j).2|+1)^2) →
      (∀ i, (p i).1≤1280 → ∃ j, p i=q j) → False) := by
  exact ⟨CirclePackingDoubledDomino.bands,CirclePackingDoubledDomino.no_elbow⟩
