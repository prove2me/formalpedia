-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_5_2_2_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:34:30.819047+00:00
-- url     : https://prove2.me/submissions/b1d4b6e8-940e-4952-b593-821416de0c04

import Definitions.hex_f7.hex_23.Def_RamanujanLostNotebook_PartI_ch05_ch05G
import Definitions.hex_d9.hex_ff.Def_RamanujanLostNotebook_PartI_ch05_ch05Separated
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_5_2_2_a`

Title: Restricted decomposition counts on gcd classes.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Theorem 5.2.2, p. 128, Theorem 5.2.2.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open Filter Topology
namespace RamanujanLostNotebook.PartI

-- Membership in the platform's restricted decomposition family.
private lemma c522_mem (m r j : ℕ) (s : Finset ℕ) :
    s ∈ ch05G m r j ↔
      s ⊆ Finset.range m ∧ s.card = r ∧ ch05Separated s ∧
        (∀ i ∈ s, ∀ k ∈ s, k + 2 ≤ i + m) ∧ (∑ i ∈ s, i) % m = j := by
  classical
  simp only [ch05G, Finset.mem_filter, Finset.mem_powerset]

-- The endpoint condition and the ordinary gap condition together
-- prohibit precisely cyclic adjacency (including the singleton at m=1).
private lemma c522_cyclic (m : ℕ) (s : Finset ℕ) (hm : 0 < m)
    (hs : s ⊆ Finset.range m) :
    (ch05Separated s ∧ (∀ i ∈ s, ∀ j ∈ s, j + 2 ≤ i + m)) ↔
      ∀ i ∈ s, ∀ j ∈ s, (i : ZMod m) + 1 ≠ (j : ZMod m) := by
  constructor
  · rintro ⟨hsep, hend⟩ i hi j hj he
    have hil : i < m := Finset.mem_range.mp (hs hi)
    have hjl : j < m := Finset.mem_range.mp (hs hj)
    have he' : ((i + 1 : ℕ) : ZMod m) = (j : ZMod m) := by
      simpa only [Nat.cast_add, Nat.cast_one] using he
    have hmod := (ZMod.natCast_eq_natCast_iff' (i + 1) j m).mp he'
    rw [Nat.mod_eq_of_lt hjl] at hmod
    by_cases h : i + 1 < m
    · rw [Nat.mod_eq_of_lt h] at hmod
      have hh := hsep i hi j hj (by omega)
      omega
    · have hi1 : i + 1 = m := by omega
      rw [hi1, Nat.mod_self] at hmod
      have hh := hend j hj i hi
      omega
  · intro h
    constructor
    · intro i hi j hj hij
      by_contra hn
      have he : j = i + 1 := by omega
      apply h i hi j hj
      rw [he, Nat.cast_add, Nat.cast_one]
    · intro i hi j hj
      have hil : i < m := Finset.mem_range.mp (hs hi)
      have hjl : j < m := Finset.mem_range.mp (hs hj)
      by_contra hn
      have hi0 : i = 0 := by omega
      have hj1 : j + 1 = m := by omega
      apply h j hj i hi
      calc
        (j : ZMod m) + 1 = ((j + 1 : ℕ) : ZMod m) := by
          rw [Nat.cast_add, Nat.cast_one]
        _ = (i : ZMod m) := by
          rw [hj1, hi0, ZMod.natCast_self, Nat.cast_zero]

private def c522Rot (m : ℕ) (e a : ZMod m) (i : ℕ) : ℕ :=
  (e * (i : ZMod m) + a).val

private lemma c522_rot_lt (m : ℕ) [NeZero m] (e a : ZMod m) (i : ℕ) :
    c522Rot m e a i < m :=
  ZMod.val_lt _

private lemma c522_rot_cast (m : ℕ) [NeZero m] (e a : ZMod m) (i : ℕ) :
    (c522Rot m e a i : ZMod m) = e * (i : ZMod m) + a :=
  ZMod.natCast_zmod_val _

private lemma c522_cast_inj (m i j : ℕ) (hi : i < m) (hj : j < m)
    (h : (i : ZMod m) = (j : ZMod m)) : i = j := by
  have he := (ZMod.natCast_eq_natCast_iff' i j m).mp h
  simpa only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using he

private lemma c522_sq_one (m : ℕ) (e : ZMod m) (he : e = 1 ∨ e = -1) : e * e = 1 := by
  rcases he with rfl | rfl <;> ring

private lemma c522_rot_inv (m : ℕ) [NeZero m] (e a : ZMod m) (he : e * e = 1)
    (i : ℕ) (hi : i < m) :
    c522Rot m e (-e * a) (c522Rot m e a i) = i := by
  apply c522_cast_inj m _ _ (c522_rot_lt m e (-e * a) _) hi
  rw [c522_rot_cast, c522_rot_cast]
  rw [mul_add, ← mul_assoc, he, one_mul]
  ring_nf

private lemma c522_rot_inj (m : ℕ) [NeZero m] (e a : ZMod m) (he : e * e = 1)
    (s : Finset ℕ) (hs : s ⊆ Finset.range m) : Set.InjOn (c522Rot m e a) (s : Set ℕ) := by
  intro i hi j hj heq
  have hi' := Finset.mem_range.mp (hs hi)
  have hj' := Finset.mem_range.mp (hs hj)
  have h1 := c522_rot_inv m e a he i hi'
  have h2 := c522_rot_inv m e a he j hj'
  rw [heq] at h1
  rw [h1] at h2
  exact h2

private lemma c522_rot_inverse (m : ℕ) [NeZero m] (e a : ZMod m) (he : e * e = 1)
    (s : Finset ℕ) (hs : s ⊆ Finset.range m) :
    (s.image (c522Rot m e a)).image (c522Rot m e (-e * a)) = s := by
  have hinv (i : ℕ) (hi : i ∈ s) : c522Rot m e (-e * a) (c522Rot m e a i) = i :=
    c522_rot_inv m e a he i (Finset.mem_range.mp (hs hi))
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    rw [hinv k hk]
    exact hk
  · intro hi
    exact Finset.mem_image.mpr
      ⟨c522Rot m e a i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, hinv i hi⟩

private lemma c522_neg_mul_neg (m : ℕ) (e a : ZMod m) (he : e * e = 1) :
    -e * (-e * a) = a := by
  have h : -e * (-e * a) = (e * e) * a := by ring
  rw [h, he, one_mul]

-- The dihedral action transports the restricted family with its sum residue
-- shifted by e*j + r*a.
private lemma c522_transport (m r j j' : ℕ) (hm : 0 < m)
    (hj : j < m) (hj' : j' < m) [NeZero m] (e a : ZMod m) (hee : e = 1 ∨ e = -1)
    (hshift : e * (j : ZMod m) + (r : ZMod m) * a = (j' : ZMod m))
    (s : Finset ℕ) (hs : s ∈ ch05G m r j) :
    s.image (c522Rot m e a) ∈ ch05G m r j' := by
  have he : e * e = 1 := c522_sq_one m e hee
  obtain ⟨hsub, hcard, hsep, hend, hsum⟩ := (c522_mem m r j s).mp hs
  let t := s.image (c522Rot m e a)
  have ht : t ⊆ Finset.range m := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (c522_rot_lt m e a k)
  have hinj := c522_rot_inj m e a he s hsub
  have hcard' : t.card = r := by
    change (s.image (c522Rot m e a)).card = r
    rw [Finset.card_image_of_injOn hinj, hcard]
  have hcyc := (c522_cyclic m s hm hsub).mp ⟨hsep, hend⟩
  have hcyc' : ∀ i ∈ t, ∀ k ∈ t, (i : ZMod m) + 1 ≠ (k : ZMod m) := by
    intro i hi k hk he'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
    simp only [c522_rot_cast] at he'
    rcases hee with rfl | rfl
    · apply hcyc u hu v hv
      simp only [one_mul] at he'
      have h1 : (u : ZMod m) + 1 + a = (v : ZMod m) + a := by
        calc
          (u : ZMod m) + 1 + a = (u : ZMod m) + a + 1 := by abel
          _ = (v : ZMod m) + a := he'
      exact add_right_cancel h1
    · apply hcyc v hv u hu
      linear_combination he'
  obtain ⟨hsep', hend'⟩ := (c522_cyclic m t hm ht).mpr hcyc'
  have hsumcast : ((∑ i ∈ s, i : ℕ) : ZMod m) = (j : ZMod m) := by
    apply (ZMod.natCast_eq_natCast_iff' (∑ i ∈ s, i) j m).mpr
    rw [hsum, Nat.mod_eq_of_lt hj]
  have hrotSum : ((∑ i ∈ t, i : ℕ) : ZMod m) = (j' : ZMod m) := by
    calc
      ((∑ i ∈ t, i : ℕ) : ZMod m) =
          ∑ i ∈ s, (e * (i : ZMod m) + a) := by
        change ((∑ i ∈ s.image (c522Rot m e a), i : ℕ) : ZMod m) = _
        rw [Nat.cast_sum, Finset.sum_image hinj]
        apply Finset.sum_congr rfl
        intro i hi
        exact c522_rot_cast m e a i
      _ = e * ((∑ i ∈ s, i : ℕ) : ZMod m) + (s.card : ZMod m) * a := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
          Nat.cast_sum]
      _ = e * (j : ZMod m) + (r : ZMod m) * a := by rw [hsumcast, hcard]
      _ = (j' : ZMod m) := hshift
  have hsum' : (∑ i ∈ t, i) % m = j' := by
    have h := (ZMod.natCast_eq_natCast_iff' (∑ i ∈ t, i) j' m).mp hrotSum
    simpa only [Nat.mod_eq_of_lt hj'] using h
  exact (c522_mem m r j' t).mpr ⟨ht, hcard', hsep', hend', hsum'⟩

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (r m j1 j2 : ℕ) (hr : 0 < r) (hm : 0 < m)
    (hj1 : j1 < m) (hj2 : j2 < m)
    (h : (Nat.gcd r m : ℤ) ∣ (j1 : ℤ) - (j2 : ℤ) ∨
      (Nat.gcd r m : ℤ) ∣ (j1 : ℤ) + (j2 : ℤ)) :
    (ch05G m r j1).card = (ch05G m r j2).card := by
  classical
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hbez : (Nat.gcd r m : ZMod m) =
      (r : ZMod m) * (Nat.gcdA r m : ZMod m) := by
    have h := congrArg (fun z : ℤ => (z : ZMod m)) (Nat.gcd_eq_gcd_ab r m)
    simpa only [Int.cast_natCast, Int.cast_add, Int.cast_mul,
      ZMod.natCast_self, zero_mul, add_zero] using h
  rcases h with h | h
  · -- Case 1: gcd | j1 - j2, use the rotation e = 1.
    obtain ⟨t, ht⟩ := h
    let e : ZMod m := 1
    let a : ZMod m := (t : ZMod m) * (Nat.gcdA r m : ZMod m)
    have hee : e = 1 ∨ e = -1 := Or.inl rfl
    have hshift : e * (j2 : ZMod m) + (r : ZMod m) * a = (j1 : ZMod m) := by
      dsimp only [e, a]
      have ht' : (j1 : ZMod m) =
          (j2 : ZMod m) + (Nat.gcd r m : ZMod m) * (t : ZMod m) := by
        have h1 := congrArg (fun z : ℤ => (z : ZMod m)) ht
        push_cast at h1
        linear_combination h1
      rw [hbez] at ht'
      rw [ht']
      ring
    symm
    refine Finset.card_bij'
      (fun s _ => s.image (c522Rot m e a))
      (fun s _ => s.image (c522Rot m e (-e * a))) ?_ ?_ ?_ ?_
    · intro s hs
      exact c522_transport m r j2 j1 hm hj2 hj1 e a hee hshift s hs
    · intro s hs
      have hback : e * (j1 : ZMod m) + (r : ZMod m) * (-e * a) = (j2 : ZMod m) := by
        have h1 := congrArg (fun z : ZMod m => e * z) hshift
        rw [mul_add, ← mul_assoc, c522_sq_one m e hee, one_mul] at h1
        rw [← h1]
        ring
      exact c522_transport m r j1 j2 hm hj1 hj2 e (-e * a) hee hback s hs
    · intro s hs
      exact c522_rot_inverse m e a (c522_sq_one m e hee) s
        ((c522_mem m r j2 s).mp hs).1
    · intro s hs
      simpa only [c522_neg_mul_neg m e a (c522_sq_one m e hee)] using
        c522_rot_inverse m e (-e * a) (c522_sq_one m e hee) s
          ((c522_mem m r j1 s).mp hs).1
  · -- Case 2: gcd | j1 + j2, use the reflection e = -1.
    obtain ⟨t, ht⟩ := h
    let e : ZMod m := -1
    let a : ZMod m := (t : ZMod m) * (Nat.gcdA r m : ZMod m)
    have hee : e = 1 ∨ e = -1 := Or.inr rfl
    have hshift : e * (j2 : ZMod m) + (r : ZMod m) * a = (j1 : ZMod m) := by
      dsimp only [e, a]
      have ht' : (j1 : ZMod m) =
          -(j2 : ZMod m) + (Nat.gcd r m : ZMod m) * (t : ZMod m) := by
        have h1 := congrArg (fun z : ℤ => (z : ZMod m)) ht
        push_cast at h1
        linear_combination h1
      rw [hbez] at ht'
      rw [ht']
      ring
    symm
    refine Finset.card_bij'
      (fun s _ => s.image (c522Rot m e a))
      (fun s _ => s.image (c522Rot m e (-e * a))) ?_ ?_ ?_ ?_
    · intro s hs
      exact c522_transport m r j2 j1 hm hj2 hj1 e a hee hshift s hs
    · intro s hs
      have hback : e * (j1 : ZMod m) + (r : ZMod m) * (-e * a) = (j2 : ZMod m) := by
        have h1 := congrArg (fun z : ZMod m => e * z) hshift
        rw [mul_add, ← mul_assoc, c522_sq_one m e hee, one_mul] at h1
        rw [← h1]
        ring
      exact c522_transport m r j1 j2 hm hj1 hj2 e (-e * a) hee hback s hs
    · intro s hs
      exact c522_rot_inverse m e a (c522_sq_one m e hee) s
        ((c522_mem m r j2 s).mp hs).1
    · intro s hs
      simpa only [c522_neg_mul_neg m e a (c522_sq_one m e hee)] using
        c522_rot_inverse m e (-e * a) (c522_sq_one m e hee) s
          ((c522_mem m r j1 s).mp hs).1
