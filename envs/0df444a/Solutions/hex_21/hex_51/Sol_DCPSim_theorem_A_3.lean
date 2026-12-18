-- Prove2me | solution 1 for DCPSim.theorem_A_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:32:13.034943+00:00
-- url     : https://prove2.me/submissions/6e9caa64-7a59-4660-9bd2-63cd33bf2004

import Mathlib
import Definitions.hex_0e.hex_03.Def_DCPSim_PhasePoly
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Theorems.hex_7d.hex_cd.Thm_DCPSim_theorem_A_4

open DCPSim

namespace P2M_A3

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-- `a ↦ 2a` from `ℤ₄` to `ℤ₈`. -/
def phi2 : ZMod 4 →+ ZMod 8 :=
  AddMonoidHom.mk' (fun a => 2 * ((a.val : ℕ) : ZMod 8)) (by decide)

/-- `a ↦ 4a` from `𝔽₂` to `ℤ₈`. -/
def phi4 : ZMod 2 →+ ZMod 8 :=
  AddMonoidHom.mk' (fun a => 4 * ((a.val : ℕ) : ZMod 8)) (by decide)

lemma phi2_apply (a : ZMod 4) : phi2 a = 2 * ((a.val : ℕ) : ZMod 8) := rfl
lemma phi4_apply (a : ZMod 2) : phi4 a = 4 * ((a.val : ℕ) : ZMod 8) := rfl

lemma bit_quad (s t : ZMod 2) :
    (4 : ZMod 8) * bitCast s * bitCast t = 2 * bitCast s + 2 * bitCast t - 2 * bitCast (s + t) := by
  revert s t
  decide

lemma bitCast_mul8 (u v : ZMod 2) : (bitCast (u * v) : ZMod 8) = bitCast u * bitCast v := by
  revert u v
  decide

lemma bitCast_add_two (s t : ZMod 2) :
    (2 : ZMod 8) * bitCast (s + t) = 2 * bitCast s + 2 * bitCast t - 4 * bitCast s * bitCast t := by
  revert s t
  decide

lemma bitCast_add_four (u v : ZMod 2) :
    (4 : ZMod 8) * bitCast (u + v) = 4 * bitCast u + 4 * bitCast v := by
  revert u v
  decide

lemma four_bitCast_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (4 : ZMod 8) * bitCast (∑ i ∈ s, f i) = ∑ i ∈ s, 4 * bitCast (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bitCast]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bitCast_add_four, ih]

/-- `2·[t₁ ⊕ ⋯ ⊕ t_k] = 2∑tᵢ − 2∑_{i ≠ j} tᵢtⱼ (mod 8)`. -/
lemma two_bitCast_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ZMod 2) :
    (2 : ZMod 8) * bitCast (∑ i ∈ s, f i) = ∑ i ∈ s, 2 * bitCast (f i) -
      2 * ∑ i ∈ s, ∑ j ∈ s, (if i ≠ j then bitCast (f i) * bitCast (f j) else 0) := by
  induction s using Finset.induction_on with
  | empty => simp [bitCast]
  | insert a s ha ih =>
      set B : ι → ZMod 8 := fun i => bitCast (f i) with hB
      have hQ : ∑ i ∈ insert a s, ∑ j ∈ insert a s, (if i ≠ j then B i * B j else 0) =
          ∑ i ∈ s, ∑ j ∈ s, (if i ≠ j then B i * B j else 0) +
            2 * ∑ j ∈ s, B a * B j := by
        rw [Finset.sum_insert ha, Finset.sum_insert ha, if_neg (not_not.mpr rfl), zero_add]
        have e1 : ∀ i ∈ s, (∑ j ∈ insert a s, (if i ≠ j then B i * B j else 0)) =
            B i * B a + ∑ j ∈ s, (if i ≠ j then B i * B j else 0) := by
          intro i hi
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          rw [Finset.sum_insert ha, if_pos hia]
        have e2 : (∑ j ∈ s, (if a ≠ j then B a * B j else 0)) = ∑ j ∈ s, B a * B j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have haj : a ≠ j := fun h => ha (h ▸ hj)
          rw [if_pos haj]
        rw [Finset.sum_congr rfl e1, e2, Finset.sum_add_distrib]
        have e3 : ∑ i ∈ s, B i * B a = ∑ j ∈ s, B a * B j :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [e3]
        ring
      have hlin : (4 : ZMod 8) * B a * bitCast (∑ i ∈ s, f i) = 4 * ∑ j ∈ s, B a * B j := by
        rw [mul_comm (4 : ZMod 8), mul_assoc, four_bitCast_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hB]
        ring
      rw [Finset.sum_insert ha]
      show 2 * bitCast (f a + ∑ i ∈ s, f i) = ∑ i ∈ insert a s, 2 * B i -
        2 * ∑ i ∈ insert a s, ∑ j ∈ insert a s, (if i ≠ j then B i * B j else 0)
      rw [bitCast_add_two, ih, hQ, Finset.sum_insert ha]
      change 2 * B a + (∑ i ∈ s, 2 * B i - 2 * ∑ i ∈ s, ∑ j ∈ s, (if i ≠ j then B i * B j else 0)) -
        4 * B a * bitCast (∑ i ∈ s, f i) = _
      rw [hlin]
      ring


lemma two_val_add (a b : ZMod 4) :
    (2 : ZMod 8) * (((a + b).val : ℕ) : ZMod 8) = 2 * ((a.val : ℕ) : ZMod 8) + 2 * ((b.val : ℕ) : ZMod 8) := by
  revert a b
  decide

lemma four_val_add (a b : ZMod 2) :
    (4 : ZMod 8) * (((a + b).val : ℕ) : ZMod 8) = 4 * ((a.val : ℕ) : ZMod 8) + 4 * ((b.val : ℕ) : ZMod 8) := by
  revert a b
  decide

lemma two_val_nsmul (k : ℕ) (a : ZMod 4) :
    (2 : ZMod 8) * (((((k : ZMod 4) * a).val : ℕ) : ZMod 8)) =
      (k : ZMod 8) * (2 * ((a.val : ℕ) : ZMod 8)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      push_cast
      rw [add_mul, one_mul, two_val_add, ih]
      ring

lemma four_val_nsmul (k : ℕ) (a : ZMod 2) :
    (4 : ZMod 8) * (((((k : ZMod 2) * a).val : ℕ) : ZMod 8)) =
      (k : ZMod 8) * (4 * ((a.val : ℕ) : ZMod 8)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      push_cast
      rw [add_mul, one_mul, four_val_add, ih]
      ring

lemma sum_ne_eq {n : ℕ} (g : Fin n → Fin n → ZMod 8) (hg : ∀ i j, g i j = g j i) :
    ∑ i, ∑ j, (if i ≠ j then g i j else 0) = 2 * ∑ i, ∑ j, (if i < j then g i j else 0) := by
  have e1 : ∀ i j, (if i ≠ j then g i j else 0) =
      (if i < j then g i j else 0) + (if j < i then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · rw [if_pos (ne_of_lt h), if_pos h, if_neg (not_lt.mpr h.le), add_zero]
    · subst h
      simp
    · rw [if_pos (ne_of_gt h), if_neg (not_lt.mpr h.le), if_pos h, zero_add]
  simp only [e1, Finset.sum_add_distrib]
  have e2 : ∑ i, ∑ j, (if j < i then g i j else 0) = ∑ i, ∑ j, (if i < j then g i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hg]
  rw [e2]
  ring

lemma cliff_zero {n : ℕ} (c : ZMod 8) : IsCliffordPP (fun _ : Bits n => c) :=
  ⟨c, 0, 0, fun x => by simp [bitCast]⟩

lemma cliff_add {n : ℕ} (f g : Bits n → ZMod 8) (hf : IsCliffordPP f) (hg : IsCliffordPP g) :
    IsCliffordPP (fun x => f x + g x) := by
  obtain ⟨d₀, α, β, hf⟩ := hf
  obtain ⟨d₀', α', β', hg⟩ := hg
  refine ⟨d₀ + d₀', α + α', β + β', fun x => ?_⟩
  have k1 : (2 : ZMod 8) * ∑ i, (((α + α') i).val : ZMod 8) * bitCast (x i) =
      2 * ∑ i, ((α i).val : ZMod 8) * bitCast (x i) +
        2 * ∑ i, ((α' i).val : ZMod 8) * bitCast (x i) := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply]
    have := two_val_add (α i) (α' i)
    linear_combination bitCast (x i) * this
  have k2 : (4 : ZMod 8) * ∑ i, ∑ j, (if i < j then (((β + β') i j).val : ZMod 8) *
      bitCast (x i) * bitCast (x j) else 0) =
      4 * ∑ i, ∑ j, (if i < j then ((β i j).val : ZMod 8) * bitCast (x i) * bitCast (x j) else 0) +
      4 * ∑ i, ∑ j, (if i < j then ((β' i j).val : ZMod 8) * bitCast (x i) * bitCast (x j)
        else 0) := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [Pi.add_apply]
      have := four_val_add (β i j) (β' i j)
      linear_combination bitCast (x i) * bitCast (x j) * this
    · ring
  show f x + g x = _
  rw [hf x, hg x, k1, k2]
  ring

lemma cliff_smul {n : ℕ} (k : ℕ) (f : Bits n → ZMod 8) (hf : IsCliffordPP f) :
    IsCliffordPP (fun x => (k : ZMod 8) * f x) := by
  obtain ⟨d₀, α, β, hf⟩ := hf
  refine ⟨k * d₀, fun i => (k : ZMod 4) * α i, fun i j => (k : ZMod 2) * β i j, fun x => ?_⟩
  have k1 : (2 : ZMod 8) * ∑ i, ((((k : ZMod 4) * α i)).val : ZMod 8) * bitCast (x i) =
      (k : ZMod 8) * (2 * ∑ i, ((α i).val : ZMod 8) * bitCast (x i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := two_val_nsmul k (α i)
    linear_combination bitCast (x i) * this
  have k2 : (4 : ZMod 8) * ∑ i, ∑ j, (if i < j then ((((k : ZMod 2) * β i j)).val : ZMod 8) *
      bitCast (x i) * bitCast (x j) else 0) =
      (k : ZMod 8) * (4 * ∑ i, ∑ j, (if i < j then ((β i j).val : ZMod 8) * bitCast (x i) *
        bitCast (x j) else 0)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · have := four_val_nsmul k (β i j)
      linear_combination bitCast (x i) * bitCast (x j) * this
    · ring
  show (k : ZMod 8) * f x = _
  rw [hf x, k1, k2]
  ring

lemma cliff_sum {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Bits n → ZMod 8)
    (hF : ∀ i ∈ s, IsCliffordPP (F i)) : IsCliffordPP (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cliff_zero (n := n) 0
  | insert a s ha ih =>
      have h1 := cliff_add (F a) _ (hF a (Finset.mem_insert_self a s))
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
      simpa [Finset.sum_insert ha] using h1

lemma cliff_parity {n : ℕ} (u : Bits n) : IsCliffordPP (fun x => 2 * bitCast (dot u x)) := by
  classical
  refine ⟨0, fun i => bitCast (u i), fun i j => u i * u j, fun x => ?_⟩
  show 2 * bitCast (∑ i, u i * x i) = _
  rw [two_bitCast_sum]
  have e1 : ∀ i, (2 : ZMod 8) * bitCast (u i * x i) =
      2 * (((bitCast (u i) : ZMod 4).val : ℕ) : ZMod 8) * bitCast (x i) := by
    intro i
    generalize u i = a
    generalize x i = b
    revert a b
    decide
  have e2 := sum_ne_eq (fun i j => (bitCast (u i * x i) : ZMod 8) * bitCast (u j * x j))
    (fun i j => mul_comm _ _)
  rw [e2]
  have e3 : ∀ i j, (4 : ZMod 8) * (bitCast (u i * x i) * bitCast (u j * x j)) =
      4 * ((((u i * u j).val : ℕ) : ZMod 8) * bitCast (x i) * bitCast (x j)) := by
    intro i j
    generalize u i = a
    generalize u j = b
    generalize x i = c
    generalize x j = e
    revert a b c e
    decide
  rw [Finset.mul_sum (s := Finset.univ) (a := (2 : ZMod 8)) (f := fun i =>
      ((bitCast (u i) : ZMod 4).val : ZMod 8) * bitCast (x i))]
  simp only [e1]
  have e4 : (2 : ZMod 8) * (2 * ∑ i, ∑ j, (if i < j then (bitCast (u i * x i) : ZMod 8) *
      bitCast (u j * x j) else 0)) = 4 * ∑ i, ∑ j, (if i < j then (((u i * u j).val : ℕ) : ZMod 8) *
      bitCast (x i) * bitCast (x j) else 0) := by
    rw [← mul_assoc, show (2 : ZMod 8) * 2 = 4 by norm_num, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact e3 i j
    · ring
  rw [e4]
  have e5 : (4 : ZMod 8) = -4 := by decide
  conv_lhs => rw [show ∀ a b : ZMod 8, a - b = a + (-1) * b from fun a b => by ring]
  rw [show (-1 : ZMod 8) * (4 * ∑ i, ∑ j, (if i < j then (((u i * u j).val : ℕ) : ZMod 8) *
      bitCast (x i) * bitCast (x j) else 0)) = 4 * ∑ i, ∑ j, (if i < j then
      (((u i * u j).val : ℕ) : ZMod 8) * bitCast (x i) * bitCast (x j) else 0) by
    rw [← mul_assoc, show (-1 : ZMod 8) * 4 = 4 by decide]]
  ring


lemma par_zero {n : ℕ} (c : ZMod 8) : IsCliffordParityForm (fun _ : Bits n => c) :=
  ⟨c, 0, fun x => by simp⟩

lemma par_add {n : ℕ} (f g : Bits n → ZMod 8) (hf : IsCliffordParityForm f)
    (hg : IsCliffordParityForm g) : IsCliffordParityForm (fun x => f x + g x) := by
  obtain ⟨d₀, b, hf⟩ := hf
  obtain ⟨d₀', b', hg⟩ := hg
  refine ⟨d₀ + d₀', b + b', fun x => ?_⟩
  show f x + g x = _
  rw [hf x, hg x]
  have k : (2 : ZMod 8) * ∑ u ∈ Finset.univ.filter (fun u : Bits n => u ≠ 0),
      (((b + b') u).val : ZMod 8) * bitCast (dot u x) =
      2 * ∑ u ∈ Finset.univ.filter (fun u : Bits n => u ≠ 0), ((b u).val : ZMod 8) * bitCast (dot u x) +
      2 * ∑ u ∈ Finset.univ.filter (fun u : Bits n => u ≠ 0), ((b' u).val : ZMod 8) *
        bitCast (dot u x) := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Pi.add_apply]
    have := two_val_add (b u) (b' u)
    linear_combination bitCast (dot u x) * this
  rw [k]
  ring

lemma par_sum {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Bits n → ZMod 8)
    (hF : ∀ i ∈ s, IsCliffordParityForm (F i)) :
    IsCliffordParityForm (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using par_zero (n := n) 0
  | insert a s ha ih =>
      have h1 := par_add (F a) _ (hF a (Finset.mem_insert_self a s))
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
      simpa [Finset.sum_insert ha] using h1

lemma par_single {n : ℕ} (u₀ : Bits n) (hu₀ : u₀ ≠ 0) (c : ZMod 4) :
    IsCliffordParityForm (fun x => 2 * ((c.val : ℕ) : ZMod 8) * bitCast (dot u₀ x)) := by
  refine ⟨0, Pi.single u₀ c, fun x => ?_⟩
  rw [Finset.sum_eq_single u₀]
  · rw [Pi.single_eq_same]
    ring
  · intro u _ hu
    rw [Pi.single_eq_of_ne hu, ZMod.val_zero, Nat.cast_zero, zero_mul]
  · intro h
    exfalso
    apply h
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hu₀⟩

lemma dot_eb {n : ℕ} (i : Fin n) (x : Bits n) : dot (eb i) x = x i := by
  unfold dot eb
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma dot_add_left {n : ℕ} (u v x : Bits n) : dot (u + v) x = dot u x + dot v x := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [add_mul]

lemma eb_ne_zero {n : ℕ} (i : Fin n) : eb i ≠ 0 := by
  intro h
  have := congrFun h i
  simp [eb] at this

lemma eb_add_ne_zero {n : ℕ} (i j : Fin n) (hij : i ≠ j) : eb i + eb j ≠ 0 := by
  intro h
  have := congrFun h i
  simp [eb, Pi.single_apply, hij] at this

lemma cliff_to_par {n : ℕ} (d : Bits n → ZMod 8) (hd : IsCliffordPP d) :
    IsCliffordParityForm d := by
  obtain ⟨d₀, α, β, hd⟩ := hd
  have hfun : d = fun x => d₀ + (∑ i, 2 * (((α i).val : ℕ) : ZMod 8) * bitCast (dot (eb i) x) +
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (2 * ((((β i j).val : ZMod 4)).val : ZMod 8) * bitCast (dot (eb i) x) +
          2 * ((((β i j).val : ZMod 4)).val : ZMod 8) * bitCast (dot (eb j) x) +
          2 * (((-((β i j).val : ZMod 4))).val : ZMod 8) * bitCast (dot (eb i + eb j) x))) := by
    funext x
    rw [hd x]
    simp only [dot_eb, dot_add_left]
    have e1 : ∀ i j, (2 * ((((β i j).val : ZMod 4)).val : ZMod 8) * bitCast (x i) +
        2 * ((((β i j).val : ZMod 4)).val : ZMod 8) * bitCast (x j) +
        2 * (((-((β i j).val : ZMod 4))).val : ZMod 8) * bitCast (x i + x j)) =
        4 * (((β i j).val : ZMod 8) * bitCast (x i) * bitCast (x j)) := by
      intro i j
      generalize β i j = a
      generalize x i = s
      generalize x j = t
      revert a s t
      decide
    simp only [e1, Finset.mul_sum]
    rw [add_assoc]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
  rw [hfun]
  refine par_add _ _ (par_zero d₀) (par_add _ _ ?_ ?_)
  · exact par_sum _ _ fun i _ => par_single (eb i) (eb_ne_zero i) (α i)
  · refine par_sum _ _ fun i _ => par_sum _ _ fun j hj => ?_
    have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
    refine par_add _ _ (par_add _ _ ?_ ?_) ?_
    · exact par_single (eb i) (eb_ne_zero i) _
    · exact par_single (eb j) (eb_ne_zero j) _
    · exact par_single (eb i + eb j) (eb_add_ne_zero i j hij) _

lemma par_to_cliff {n : ℕ} (d : Bits n → ZMod 8) (hd : IsCliffordParityForm d) :
    IsCliffordPP d := by
  obtain ⟨d₀, b, hd⟩ := hd
  have hfun : d = fun x => d₀ + ∑ u ∈ Finset.univ.filter (fun u : Bits n => u ≠ 0),
      (((b u).val : ℕ) : ZMod 8) * (2 * bitCast (dot u x)) := by
    funext x
    rw [hd x, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  rw [hfun]
  exact cliff_add _ _ (cliff_zero d₀) (cliff_sum _ _ fun u _ => cliff_smul _ _ (cliff_parity u))


lemma omega8_prim : IsPrimitiveRoot ω8 8 := by
  have h := Complex.isPrimitiveRoot_exp 8 (by norm_num)
  have e : ω8 = Complex.exp (2 * Real.pi * Complex.I / (8 : ℕ)) := by
    unfold ω8
    congr 1
    push_cast
    ring
  rw [e]
  exact h

lemma w8_add (a b : ZMod 8) : w8 (a + b) = w8 a * w8 b := by
  unfold w8
  rw [ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ omega8_prim.pow_eq_one).symm

lemma w8_inj {a b : ZMod 8} (h : w8 a = w8 b) : a = b := by
  unfold w8 at h
  exact ZMod.val_injective 8 (omega8_prim.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)

lemma norm_ω8 : ‖ω8‖ = 1 := by
  unfold ω8
  have : (Real.pi / 4 * Complex.I : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma norm_w8 (a : ZMod 8) : ‖w8 a‖ = 1 := by
  unfold w8
  rw [norm_pow, norm_ω8, one_pow]

lemma w8_zero : w8 0 = 1 := by simp [w8]

lemma w8_mul_conj (a : ZMod 8) : w8 a * (starRingEnd ℂ) (w8 a) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_w8]
  simp

lemma conj_w8 (a : ZMod 8) : (starRingEnd ℂ) (w8 a) = w8 (-a) := by
  have h1 := w8_mul_conj a
  have h2 : w8 a * w8 (-a) = 1 := by rw [← w8_add, add_neg_cancel, w8_zero]
  have hne : w8 a ≠ 0 := by
    intro h; have := norm_w8 a; rw [h, norm_zero] at this; exact zero_ne_one this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

lemma ω8_sq : ω8 ^ 2 = Complex.I := by
  unfold ω8
  rw [← Complex.exp_nat_mul]
  have : ((2 : ℕ) : ℂ) * (Real.pi / 4 * Complex.I) = (Real.pi / 2 : ℝ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

lemma I_pow_eq_w8 (k : ℕ) : Complex.I ^ k = w8 (2 * (k : ZMod 8)) := by
  unfold w8
  rw [← ω8_sq, ← pow_mul]
  rw [pow_eq_pow_mod _ omega8_prim.pow_eq_one]
  congr 1
  rw [ZMod.val_mul, ZMod.val_natCast]
  have : (2 : ZMod 8).val = 2 := rfl
  rw [this]
  omega

lemma neg_one_pow_eq_w8 (t : ZMod 2) : (-1 : ℂ) ^ t.val = w8 (4 * bitCast t) := by
  rcases zmod2_cases t with rfl | rfl
  · simp [w8, bitCast]
  · have h4 : ((4 : ZMod 8) * bitCast (1 : ZMod 2)).val = 4 := by decide
    unfold w8
    rw [h4]
    have : ω8 ^ 4 = -1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ω8_sq, Complex.I_sq]
    rw [this, show (1 : ZMod 2).val = 1 from rfl, pow_one]

lemma I_pow_mod (k : ℕ) : Complex.I ^ (k % 4) = Complex.I ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]

lemma neg_one_pow_add (s t : ZMod 2) :
    (-1 : ℂ) ^ (s + t).val = (-1 : ℂ) ^ s.val * (-1 : ℂ) ^ t.val := by
  rw [ZMod.val_add, ← pow_add, ← neg_one_pow_eq_pow_mod_two]

lemma Xs_apply {n : ℕ} (a : Bits n) (y z : Bits n) : Xs a y z = if y = z + a then 1 else 0 := rfl

lemma Zs_zero {n : ℕ} : Zs (0 : Bits n) = 1 := by
  unfold Zs
  have : (fun x : Bits n => (-1 : ℂ) ^ (dot 0 x).val) = fun _ => 1 := by
    funext x
    simp [dot]
  rw [this, Matrix.diagonal_one]


lemma exp_mul_conj (θ : ℝ) :
    Complex.exp (θ * Complex.I) * (starRingEnd ℂ) (Complex.exp (θ * Complex.I)) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  simp

lemma cliff_to_diag {n : ℕ} (d : Bits n → ZMod 8) (hd : IsCliffordPP d) :
    ∃ U : Mat n, IsDiagClifford U ∧
      ∃ θ : ℝ, ∀ x, U x x = Complex.exp (θ * Complex.I) * w8 (d x) := by
  set u : Bits n → ℂ := fun x => w8 (d x) with hu
  refine ⟨Matrix.diagonal u, ⟨Matrix.isDiag_diagonal u, ?_, ?_⟩, 0, fun x => ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext x
    simp only [Pi.star_apply, hu, Complex.star_def]
    exact w8_mul_conj (d x)
  · rintro P ⟨c, a, b, rfl⟩
    obtain ⟨r, ℓ, hℓ, hder⟩ := theorem_A_4 d hd a
    obtain ⟨w, hw⟩ := hℓ
    refine ⟨⟨(c.val + r.val) % 4, Nat.mod_lt _ (by norm_num)⟩, a, b + w, ?_⟩
    ext y z
    simp only [Zs, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Xs_apply, Pi.star_apply]
    split_ifs with h
    · subst h
      have e1 : u (z + a) * star (u z) = Complex.I ^ r.val * (-1 : ℂ) ^ (dot w z).val := by
        simp only [hu]
        rw [Complex.star_def, conj_w8, ← w8_add,
          show d (z + a) + -d z = dderiv a d z by unfold dderiv; ring, hder z, w8_add, hw z,
          ← neg_one_pow_eq_w8, ← I_pow_eq_w8]
      have e2 : Complex.I ^ ((c.val + r.val) % 4) = Complex.I ^ c.val * Complex.I ^ r.val := by
        rw [I_pow_mod, pow_add]
      have e3 : (-1 : ℂ) ^ (dot (b + w) z).val = (-1 : ℂ) ^ (dot b z).val * (-1 : ℂ) ^ (dot w z).val := by
        rw [dot_add_left, neg_one_pow_add]
      show u (z + a) * (Complex.I ^ (c : ℕ) * (1 * (-1 : ℂ) ^ (dot b z).val)) * star (u z) =
        Complex.I ^ ((c.val + r.val) % 4) * (1 * (-1 : ℂ) ^ (dot (b + w) z).val)
      rw [e2, e3]
      linear_combination (Complex.I ^ c.val * (-1 : ℂ) ^ (dot b z).val) * e1
    · ring
  · simp [Matrix.diagonal_apply, hu]

lemma diag_to_cliff {n : ℕ} (d : Bits n → ZMod 8) (U : Mat n) (hU : IsDiagClifford U) (θ : ℝ)
    (hθ : ∀ x, U x x = Complex.exp (θ * Complex.I) * w8 (d x)) : IsCliffordPP d := by
  obtain ⟨hdiag, _, hnorm⟩ := hU
  set u : Bits n → ℂ := fun x => U x x with hu
  have hU' : U = Matrix.diagonal u := hdiag.diagonal_diag.symm
  -- first derivatives along basis vectors
  have hder : ∀ j : Fin n, ∃ (c : Fin 4) (b : Bits n), ∀ z,
      d (z + eb j) - d z = 2 * ((c : ℕ) : ZMod 8) + 4 * bitCast (dot b z) := by
    intro j
    have hP : Xq j ∈ PauliSet n := ⟨0, eb j, 0, by simp [Xq, Zs_zero]⟩
    obtain ⟨c, a, b, hcab⟩ := hnorm (Xq j) hP
    refine ⟨c, b, fun z => ?_⟩
    have h1 := congrFun (congrFun hcab (z + eb j)) z
    rw [hU'] at h1
    simp only [Zs, Xq, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Xs_apply,
      Pi.star_apply, if_true] at h1
    have hprod : u (z + eb j) * star (u z) = w8 (d (z + eb j) - d z) := by
      simp only [hu, hθ, Complex.star_def, map_mul, conj_w8]
      rw [sub_eq_add_neg, w8_add]
      linear_combination (w8 (d (z + eb j)) * w8 (-d z)) * exp_mul_conj θ
    have hne : u (z + eb j) * star (u z) ≠ 0 := by
      rw [hprod]
      intro h0
      have := norm_w8 (d (z + eb j) - d z)
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    by_cases ha : z + eb j = z + a
    · rw [if_pos ha] at h1
      apply w8_inj
      rw [← hprod, w8_add, ← I_pow_eq_w8, ← neg_one_pow_eq_w8]
      linear_combination h1
    · rw [if_neg ha] at h1
      exfalso
      apply hne
      linear_combination h1
  choose c b hcb using hder
  -- telescoping along the coordinates
  have htel : ∀ k : ℕ, k ≤ n → ∀ z : Bits n,
      d (fun i => if i.val < k then z i else 0) = d 0 + ∑ j : Fin n, (if j.val < k then
        (2 * ((c j : ℕ) : ZMod 8) * bitCast (z j) + ∑ i : Fin n, (if i < j then
          4 * (bitCast (b j i) * bitCast (z i) * bitCast (z j)) else 0)) else 0) := by
    intro k
    induction k with
    | zero =>
        intro _ z
        have : (fun i : Fin n => if i.val < 0 then z i else 0) = 0 := by
          funext i; simp
        rw [this]
        simp
    | succ k ih =>
        intro hk z
        set jk : Fin n := ⟨k, by omega⟩ with hjk
        set t : Bits n := fun i => if i.val < k then z i else 0 with ht
        have htrunc : (fun i : Fin n => if i.val < k + 1 then z i else 0) = t + z jk • eb jk := by
          funext i
          simp only [ht, Pi.add_apply, Pi.smul_apply, eb, smul_eq_mul]
          by_cases h1 : i.val < k
          · have hne : i ≠ jk := fun h => by rw [h] at h1; simp [hjk] at h1
            rw [if_pos (by omega), if_pos h1, Pi.single_eq_of_ne hne, mul_zero, add_zero]
          · by_cases h2 : i = jk
            · subst h2
              simp [hjk]
            · have h3 : ¬ i.val < k + 1 := by
                intro h
                apply h2
                apply Fin.ext
                simp [hjk]
                omega
              rw [if_neg h3, if_neg h1, Pi.single_eq_of_ne h2, mul_zero, add_zero]
        rw [htrunc]
        have ihk := ih (by omega) z
        have hsplit : ∀ F : Fin n → ZMod 8, ∑ j : Fin n, (if j.val < k + 1 then F j else 0) =
            ∑ j : Fin n, (if j.val < k then F j else 0) + F jk := by
          intro F
          have e : ∀ j : Fin n, (if j.val < k + 1 then F j else 0) =
              (if j.val < k then F j else 0) + (if j = jk then F j else 0) := by
            intro j
            by_cases h1 : j.val < k
            · have hne : j ≠ jk := fun h => by rw [h] at h1; simp [hjk] at h1
              rw [if_pos (by omega), if_pos h1, if_neg hne, add_zero]
            · by_cases h2 : j = jk
              · subst h2
                simp [hjk]
              · have h3 : ¬ j.val < k + 1 := by
                  intro h
                  apply h2
                  apply Fin.ext
                  simp [hjk]
                  omega
                rw [if_neg h3, if_neg h1, if_neg h2, add_zero]
          simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [hsplit, ← add_assoc, ← ihk]
        rcases zmod2_cases (z jk) with h0 | h1
        · rw [h0, zero_smul, add_zero]
          have : (bitCast (0 : ZMod 2) : ZMod 8) = 0 := by decide
          simp [this]
          rfl
        · rw [h1, one_smul]
          have hd := hcb jk t
          have hdot : (4 : ZMod 8) * bitCast (dot (b jk) t) = ∑ i : Fin n, (if i < jk then
              4 * (bitCast (b jk i) * bitCast (z i) * bitCast (1 : ZMod 2)) else 0) := by
            unfold dot
            rw [four_bitCast_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [ht]
            have hiff : i < jk ↔ i.val < k := by rw [Fin.lt_def]
            by_cases hi : i.val < k
            · rw [if_pos hi, if_pos (hiff.mpr hi), bitCast_mul8]
              have : (bitCast (1 : ZMod 2) : ZMod 8) = 1 := by decide
              rw [this]
              ring
            · rw [if_neg hi, if_neg (fun h => hi (hiff.mp h)), mul_zero]
              decide
          have h1' : (bitCast (1 : ZMod 2) : ZMod 8) = 1 := by decide
          rw [h1'] at hdot ⊢
          linear_combination hd + hdot
  -- conclusion
  refine ⟨d 0, fun j => ((c j : ℕ) : ZMod 4), fun i j => b j i, fun z => ?_⟩
  have h := htel n le_rfl z
  have hz : (fun i : Fin n => if i.val < n then z i else 0) = z := by
    funext i
    rw [if_pos i.isLt]
  rw [hz] at h
  rw [h]
  simp only [Fin.is_lt, if_true]
  have hc : ∀ j, ((((c j : ℕ) : ZMod 4).val : ℕ) : ZMod 8) = ((c j : ℕ) : ZMod 8) := by
    intro j
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (c j).isLt]
  simp only [hc]
  rw [Finset.sum_add_distrib, add_assoc]
  congr 1
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · unfold bitCast
      ring
    · ring

end P2M_A3

open P2M_A3

/-- arXiv:2610.06811v1, Theorem A.3, p. 25 (Clifford phase polynomials). A function
`d : 𝔽₂ⁿ → ℤ₈` is the phase function of a diagonal Clifford operator up to global phase
(`U|x⟩ = e^{iθ} ω₈^{d(x)}|x⟩`) iff it has the form (A.7)
`d(x) = d₀ + 2∑ αᵢxᵢ + 4∑_{i<j} β_{ij}xᵢxⱼ (mod 8)`, and (A.7) is equivalent to (A.8)
`d(x) = d₀ + 2∑_{u ≠ 0} b_u⟨u, x⟩ (mod 8)` (`d₀ ∈ ℤ₈`, `αᵢ, b_u ∈ ℤ₄`, `β_{ij} ∈ 𝔽₂`). -/
theorem solution {n : ℕ} (d : Bits n → ZMod 8) :
    ((∃ U : Mat n, IsDiagClifford U ∧ ∃ θ : ℝ, ∀ x, U x x = Complex.exp (θ * Complex.I) * w8 (d x))
      ↔ IsCliffordPP d) ∧
    (IsCliffordPP d ↔ IsCliffordParityForm d) 
:= by
  exact ⟨⟨fun ⟨U, hU, θ, hθ⟩ => diag_to_cliff d U hU θ hθ, cliff_to_diag d⟩,
    ⟨cliff_to_par d, par_to_cliff d⟩⟩
