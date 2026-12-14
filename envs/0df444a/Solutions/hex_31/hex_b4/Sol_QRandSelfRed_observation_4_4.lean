-- Prove2me | solution 1 for QRandSelfRed.observation_4_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:08:02.382244+00:00
-- url     : https://prove2.me/submissions/214c2cc4-309a-493d-a1fa-4e27a0fa1c3e

import Definitions.hex_b5.hex_39.Def_QRandSelfRed_Tree

open Matrix
open QRandSelfRed

namespace P2M_31b4cb77

/-- The two children split the coordinate interval of an internal node. -/
lemma nodeVec_child_add {𝔽 : Type} [Field 𝔽] {n : ℕ} (x : Fin n → 𝔽) (b : ℕ) {h : ℕ}
    (u : Node h) (hu : (u.1 : ℕ) < h) :
    nodeVec x b u = nodeVec x b (u.child hu false) + nodeVec x b (u.child hu true) := by
  obtain ⟨e, he⟩ : ∃ e, h - (u.1 : ℕ) = e + 1 := ⟨h - ((u.1 : ℕ) + 1), by omega⟩
  have he' : h - ((u.1 : ℕ) + 1) = e := by omega
  have e1 : (u.child hu false).lo b = 2 * ((u.2 : ℕ) * (2 ^ e * b)) := by
    simp only [Node.lo, Node.child, Fin.val_mk, Bool.toNat_false, add_zero, he']
    ring
  have e2 : (u.child hu false).hi b = 2 * ((u.2 : ℕ) * (2 ^ e * b)) + 2 ^ e * b := by
    simp only [Node.hi, Node.child, Fin.val_mk, Bool.toNat_false, add_zero, he']
    ring
  have e3 : (u.child hu true).lo b = 2 * ((u.2 : ℕ) * (2 ^ e * b)) + 2 ^ e * b := by
    simp only [Node.lo, Node.child, Fin.val_mk, Bool.toNat_true, he']
    ring
  have e4 : (u.child hu true).hi b = 2 * ((u.2 : ℕ) * (2 ^ e * b)) + 2 * (2 ^ e * b) := by
    simp only [Node.hi, Node.child, Fin.val_mk, Bool.toNat_true, he']
    ring
  have e5 : u.lo b = 2 * ((u.2 : ℕ) * (2 ^ e * b)) := by
    simp only [Node.lo, he]
    ring
  have e6 : u.hi b = 2 * ((u.2 : ℕ) * (2 ^ e * b)) + 2 * (2 ^ e * b) := by
    simp only [Node.hi, he]
    ring
  funext j
  simp only [nodeVec, Pi.add_apply, e1, e2, e3, e4, e5, e6]
  generalize (u.2 : ℕ) * (2 ^ e * b) = P
  generalize 2 ^ e * b = m
  split_ifs <;> first | (exfalso; omega) | simp

/-- A child is a proper descendant. -/
lemma child_isProperDesc {h : ℕ} (u : Node h) (hu : (u.1 : ℕ) < h) (c : Bool) :
    (u.child hu c).IsProperDesc u := by
  have hc : c.toNat ≤ 1 := Bool.toNat_le c
  refine ⟨?_, ?_⟩
  · simp [Node.child]
  · simp only [Node.child, Fin.val_mk]
    rw [show (u.1 : ℕ) + 1 - (u.1 : ℕ) = 1 by omega, pow_one]
    omega

/-- A proper descendant of a child is a proper descendant. -/
lemma isProperDesc_of_child {h : ℕ} (u : Node h) (hu : (u.1 : ℕ) < h) (c : Bool)
    (u' : Node h) (hd : u'.IsProperDesc (u.child hu c)) : u'.IsProperDesc u := by
  have hc : c.toNat ≤ 1 := Bool.toNat_le c
  obtain ⟨h1, h2⟩ := hd
  simp only [Node.child, Fin.val_mk] at h1 h2
  refine ⟨by omega, ?_⟩
  have : (u'.1 : ℕ) - (u.1 : ℕ) = ((u'.1 : ℕ) - ((u.1 : ℕ) + 1)) + 1 := by omega
  rw [this, pow_succ, ← Nat.div_div_eq_div_mul, h2]
  omega

/-- Part 1: a subtree with no bad node computes `M v_u`. -/
lemma part1 {𝔽 : Type} [Field 𝔽] {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝔽)
    (x : Fin n → 𝔽) (b : ℕ) {h : ℕ} (y : Node h → Fin n → 𝔽) :
    ∀ k : ℕ, ∀ u : Node h, h - (u.1 : ℕ) ≤ k →
      (∀ u' : Node h, (u' = u ∨ u'.IsProperDesc u) → ¬ IsBad M x b y u') →
        y u = M *ᵥ nodeVec x b u := by
  intro k
  induction k with
  | zero =>
    intro u hk hno
    have hleaf : ¬ ((u.1 : ℕ) < h) := by omega
    have hnb := hno u (Or.inl rfl)
    unfold IsBad at hnb
    rw [dif_neg hleaf] at hnb
    exact not_not.mp hnb
  | succ k ih =>
    intro u hk hno
    by_cases hu : (u.1 : ℕ) < h
    · have hnb := hno u (Or.inl rfl)
      unfold IsBad at hnb
      rw [dif_pos hu] at hnb
      rw [not_not.mp hnb, nodeVec_child_add x b u hu, Matrix.mulVec_add]
      congr 1
      · apply ih
        · simp only [Node.child, Fin.val_mk]; omega
        · intro u' hu'
          apply hno
          right
          rcases hu' with rfl | hd
          · exact child_isProperDesc u hu false
          · exact isProperDesc_of_child u hu false u' hd
      · apply ih
        · simp only [Node.child, Fin.val_mk]; omega
        · intro u' hu'
          apply hno
          right
          rcases hu' with rfl | hd
          · exact child_isProperDesc u hu true
          · exact isProperDesc_of_child u hu true u' hd
    · have hnb := hno u (Or.inl rfl)
      unfold IsBad at hnb
      rw [dif_neg hu] at hnb
      exact not_not.mp hnb

/-- The root vector is `x`. -/
lemma nodeVec_root {𝔽 : Type} [Field 𝔽] {n : ℕ} (x : Fin n → 𝔽) (b : ℕ) (hb : 1 ≤ b) :
    nodeVec x b (Node.root (treeHeight n b)) = x := by
  funext j
  have hq : n ≤ (n + b - 1) / b * b := by
    have h1 := Nat.div_add_mod (n + b - 1) b
    have h2 := Nat.mod_lt (n + b - 1) (show 0 < b by omega)
    rw [Nat.mul_comm] at h1
    omega
  have hpow : (n + b - 1) / b ≤ 2 ^ treeHeight n b :=
    Nat.le_pow_clog (by norm_num) _
  have hle : (n + b - 1) / b * b ≤ 2 ^ treeHeight n b * b := Nat.mul_le_mul_right b hpow
  have hj := j.2
  have hlo : (Node.root (treeHeight n b)).lo b = 0 := by
    simp [Node.lo, Node.root]
  have hhi : (Node.root (treeHeight n b)).hi b = 2 ^ treeHeight n b * b := by
    simp [Node.hi, Node.root]
  simp only [nodeVec, hlo, hhi]
  rw [if_pos ⟨Nat.zero_le _, by omega⟩]

end P2M_31b4cb77

theorem solution {𝔽 : Type} [Field 𝔽] {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝔽)
    (x : Fin n → 𝔽) (b : ℕ) (hb : 1 ≤ b) (y : Node (treeHeight n b) → Fin n → 𝔽) :
    (∀ u : Node (treeHeight n b),
      (∀ u' : Node (treeHeight n b), (u' = u ∨ u'.IsProperDesc u) → ¬ IsBad M x b y u') →
        y u = M *ᵥ nodeVec x b u) ∧
    ((∀ u : Node (treeHeight n b), ¬ IsBad M x b y u) →
      y (Node.root (treeHeight n b)) = M *ᵥ x) := by
  refine ⟨fun u hno => P2M_31b4cb77.part1 M x b y _ u le_rfl hno, fun hall => ?_⟩
  rw [← P2M_31b4cb77.nodeVec_root x b hb]
  exact P2M_31b4cb77.part1 M x b y _ _ le_rfl (fun u' _ => hall u')
