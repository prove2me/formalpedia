-- Prove2me | solution 1 for IDPDilation.path_dual_treedepth
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:44:33.144138+00:00
-- url     : https://prove2.me/submissions/19a43e22-0614-4609-914b-8f404f43df0b

import Mathlib
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth

namespace IDPDilation.PTDAux

theorem union_of {ρ τ : Type} [DecidableEq ρ] (A : Matrix ρ τ ℤ) (d : ℕ) (S T : Finset ρ)
    (hd : Disjoint S T) (hsep : ∀ i ∈ S, ∀ i' ∈ T, ∀ j, A i j = 0 ∨ A i' j = 0)
    (hS : DualTDLe A d S) (hT : DualTDLe A d T) : DualTDLe A d (S ∪ T) := by
  rcases S.eq_empty_or_nonempty with h | h
  · subst h; simpa using hT
  rcases T.eq_empty_or_nonempty with h' | h'
  · subst h'; simpa using hS
  exact DualTDLe.split d S T hd h h' hsep hS hT

def ival (k a len : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun i => a ≤ i.val ∧ i.val < a + len

theorem main {k : ℕ} {τ : Type} (A : Matrix (Fin k) τ ℤ)
    (hpath : ∀ i i' : Fin k, i.val + 2 ≤ i'.val → ∀ j, A i j = 0 ∨ A i' j = 0) :
    ∀ d len a, a + len ≤ k → len < 2 ^ d → DualTDLe A d (ival k a len) := by
  intro d
  induction d with
  | zero =>
    intro len a _ hlen
    have : len = 0 := by simpa using hlen
    subst this
    have : ival k a 0 = ∅ := by
      ext i; simp [ival]
    rw [this]; exact DualTDLe.empty 0
  | succ d ih =>
    intro len a hak hlen
    rcases Nat.eq_zero_or_pos len with h0 | hpos
    · subst h0
      have : ival k a 0 = ∅ := by
        ext i; simp [ival]
      rw [this]; exact DualTDLe.empty _
    set h := len / 2 with hh
    have hmid : a + h < k := by omega
    let mid : Fin k := ⟨a + h, hmid⟩
    have hL := ih h a (by omega) (by rw [pow_succ] at hlen; omega)
    have hR := ih (len - h - 1) (a + h + 1) (by omega) (by rw [pow_succ] at hlen; omega)
    have hU := union_of A d _ _ (by
        rw [Finset.disjoint_left]; intro i hi hi'; simp [ival] at hi hi'; omega)
      (by
        intro i hi i' hi' j
        simp [ival] at hi hi'
        exact hpath i i' (by omega) j) hL hR
    have e : ival k a len = insert mid (ival k a h ∪ ival k (a + h + 1) (len - h - 1)) := by
      ext i
      simp only [ival, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, mid, Fin.ext_iff]
      omega
    rw [e]
    refine DualTDLe.remove d _ mid ?_ hU
    simp [ival, mid]

end IDPDilation.PTDAux

open IDPDilation in
theorem solution {k : ℕ} {τ : Type} (A : Matrix (Fin k) τ ℤ)
    (hpath : ∀ i i' : Fin k, i.val + 2 ≤ i'.val → ∀ j, A i j = 0 ∨ A i' j = 0)
    (d : ℕ) (hk : k < 2 ^ d) : DualTDLe A d Finset.univ := by
  have := IDPDilation.PTDAux.main A hpath d k 0 (by omega) hk
  have e : IDPDilation.PTDAux.ival k 0 k = Finset.univ := by
    ext i; simp [IDPDilation.PTDAux.ival]
  rwa [e] at this
