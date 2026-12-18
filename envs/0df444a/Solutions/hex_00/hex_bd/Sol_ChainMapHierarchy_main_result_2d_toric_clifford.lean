-- Prove2me | solution 1 for ChainMapHierarchy.main_result_2d_toric_clifford
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:19:33.754526+00:00
-- url     : https://prove2.me/submissions/757c38c5-9996-42c1-afc3-2558cb56e275

import Mathlib
import Definitions.hex_62.hex_ec.Def_ChainMapHierarchy_ToricCodes

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

open Matrix
open scoped Classical

namespace W92

variable {n : ℕ}

abbrev Pos (n : ℕ) := Fin 2 → Fin (n + 2)
def e (μ : Fin 2) : Pos n := Pi.single μ 1
abbrev Coch (n : ℕ) := Fin 2 → Pos n → ZMod 2

def cobd (u : Pos n → ZMod 2) : Coch n := fun μ p => u (p + e μ) + u p
def IsCoc (A : Coch n) : Prop := ∀ μ ν p, A μ p + A μ (p + e ν) + A ν p + A ν (p + e μ) = 0

lemma IsCoc.at {A : Coch n} (hA : IsCoc A) (μ ν : Fin 2) (p q1 q2 : Pos n)
    (h1 : p + e ν = q1) (h2 : p + e μ = q2) : A μ p + A μ q1 + A ν p + A ν q2 = 0 := by
  subst h1; subst h2; exact hA μ ν p

def sg : Fin 2 → Fin 2 → Fin 2 := ![![0, 1], ![1, 0]]

lemma sg00 : sg 0 0 = 0 := rfl
lemma sg01 : sg 0 1 = 1 := rfl
lemma sg10 : sg 1 0 = 1 := rfl
lemma sg11 : sg 1 1 = 0 := rfl

/-- the 2D cup product of two 1-cochains, evaluated on the fundamental class -/
def cup (A B : Coch n) : ZMod 2 :=
  ∑ r, ∑ j : Fin 2, A (sg j 0) r * B (sg j 1) (r + e (sg j 0))

lemma shift_sum (v : Pos n) (f : Pos n → ZMod 2) : ∑ r, f (r + v) = ∑ r, f r :=
  Equiv.sum_comp (Equiv.addRight v) f

lemma isCoc_cobd (u : Pos n → ZMod 2) : IsCoc (cobd u) := by
  intro μ ν p
  simp only [cobd]
  have : p + e ν + e μ = p + e μ + e ν := by abel
  rw [this]
  ring_nf
  reduce_mod_char

lemma isCoc_add {A B : Coch n} (hA : IsCoc A) (hB : IsCoc B) : IsCoc (A + B) := by
  intro μ ν p
  simp only [Pi.add_apply]
  linear_combination hA μ ν p + hB μ ν p

lemma isCoc_smul {A : Coch n} (c : ZMod 2) (hA : IsCoc A) : IsCoc (c • A) := by
  intro μ ν p
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination c * hA μ ν p

lemma isCoc_sum {ι : Type} (s : Finset ι) (f : ι → Coch n) (hf : ∀ i ∈ s, IsCoc (f i)) :
    IsCoc (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => intro μ ν p; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isCoc_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma cup_cobd1 (u : Pos n → ZMod 2) (B : Coch n) (hB : IsCoc B) : cup (cobd u) B = 0 := by
  unfold cup cobd
  simp only [Fin.sum_univ_two, sg00, sg01, sg10, sg11]
  have h1 : ∑ r : Pos n, u (r + e 0) * B 1 (r + e 0) = ∑ r, u r * B 1 r :=
    shift_sum (e 0) (fun q => u q * B 1 q)
  have h2 : ∑ r : Pos n, u (r + e 1) * B 0 (r + e 1) = ∑ r, u r * B 0 r :=
    shift_sum (e 1) (fun q => u q * B 0 q)
  calc ∑ r, ((u (r + e 0) + u r) * B 1 (r + e 0) + (u (r + e 1) + u r) * B 0 (r + e 1))
      = (∑ r, u (r + e 0) * B 1 (r + e 0)) + (∑ r, u (r + e 1) * B 0 (r + e 1)) +
        ∑ r, u r * (B 1 (r + e 0) + B 0 (r + e 1)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r _; ring
    _ = ∑ r, u r * (B 1 r + B 1 (r + e 0) + B 0 r + B 0 (r + e 1)) := by
        rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r _; ring
    _ = 0 := by
        apply Finset.sum_eq_zero; intro r _; rw [hB 1 0 r]; ring

lemma cup_cobd2 (u : Pos n → ZMod 2) (A : Coch n) (hA : IsCoc A) : cup A (cobd u) = 0 := by
  unfold cup cobd
  simp only [Fin.sum_univ_two, sg00, sg01, sg10, sg11]
  have h1 : ∑ r : Pos n, A 0 r * u (r + e 0) = ∑ q, A 0 (q + e 1) * u (q + e 0 + e 1) := by
    rw [← shift_sum (e 1)]; apply Finset.sum_congr rfl; intro q _
    rw [show q + e 1 + e 0 = q + e 0 + e 1 by abel]
  have h2 : ∑ r : Pos n, A 1 r * u (r + e 1) = ∑ q, A 1 (q + e 0) * u (q + e 0 + e 1) := by
    rw [← shift_sum (e 0)]
  calc ∑ r, (A 0 r * (u (r + e 0 + e 1) + u (r + e 0)) + A 1 r * (u (r + e 1 + e 0) + u (r + e 1)))
      = (∑ r, (A 0 r + A 1 r) * u (r + e 0 + e 1)) + (∑ r, A 0 r * u (r + e 0)) +
        ∑ r, A 1 r * u (r + e 1) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r _
        rw [show r + e 1 + e 0 = r + e 0 + e 1 by abel]; ring
    _ = ∑ q, (A 0 q + A 0 (q + e 1) + A 1 q + A 1 (q + e 0)) * u (q + e 0 + e 1) := by
        rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r _; ring
    _ = 0 := by
        apply Finset.sum_eq_zero; intro r _; rw [hA 0 1 r]; ring

/-! ## Folds, lattice maps, pullbacks -/

def hv (n i : ℕ) : ℕ := min i (n + 2 - i) / 2

def h (i : Fin (n + 2)) : Fin (n + 2) := ⟨hv n i.val, by unfold hv; omega⟩

lemma h_val (i : Fin (n + 2)) : (h i).val = hv n i.val := rfl

lemma h_lt (i : Fin (n + 2)) : (h i).val + 1 < n + 2 := by
  rw [h_val]; unfold hv; omega

lemma val_add_one' (i : Fin (n + 2)) : (i + 1).val = if i.val = n + 1 then 0 else i.val + 1 := by
  rw [Fin.val_add_one]
  by_cases hi : i = Fin.last (n + 1)
  · subst hi; simp
  · have : i.val ≠ n + 1 := fun h' => hi (Fin.ext (by simp [h']))
    simp [hi, this]

def asc (i : Fin (n + 2)) : Prop := (h (i + 1)).val = (h i).val + 1
def desc (i : Fin (n + 2)) : Prop := (h i).val = (h (i + 1)).val + 1

lemma h_step (i : Fin (n + 2)) : (h (i + 1)).val = (h i).val ∨ asc i ∨ desc i := by
  unfold asc desc
  rw [h_val, h_val, val_add_one']
  have := i.isLt
  unfold hv
  split_ifs <;> omega

lemma h_succ_of_asc {i : Fin (n + 2)} (hi : asc i) : h (i + 1) = h i + 1 := by
  apply Fin.ext
  rw [Fin.val_add, hi]
  have h1 : (1 : Fin (n + 2)).val = 1 := by simp
  rw [h1, Nat.mod_eq_of_lt (h_lt i)]

lemma h_of_desc {i : Fin (n + 2)} (hi : desc i) : h i = h (i + 1) + 1 := by
  apply Fin.ext
  rw [Fin.val_add, hi]
  have h1 : (1 : Fin (n + 2)).val = 1 := by simp
  rw [h1, Nat.mod_eq_of_lt (h_lt _)]

def pi (a k : Fin 2) : Equiv.Perm (Fin 2) := Equiv.swap a k

lemma pi_pi (a k μ : Fin 2) : pi a k (pi a k μ) = μ := Equiv.swap_apply_self _ _ _

lemma pi_k (a k : Fin 2) : pi a k k = a := Equiv.swap_apply_right _ _

lemma pi_a (a k : Fin 2) : pi a k a = k := Equiv.swap_apply_left _ _

lemma pi_eq_iff (a k μ c : Fin 2) : pi a k μ = c ↔ μ = pi a k c := by
  constructor
  · intro h'; rw [← h', pi_pi]
  · intro h'; rw [h', pi_pi]

/-- The lattice map: code coordinate `c` reads the lattice coordinate `pi a k c`, identically when
that coordinate is `k`, through the fold otherwise. -/
def g (a k : Fin 2) (r : Pos n) : Pos n :=
  fun c => if pi a k c = k then r (pi a k c) else h (r (pi a k c))

lemma e_apply (μ c : Fin 2) : (e μ : Pos n) c = if c = μ then 1 else 0 := by
  unfold e; rw [Pi.single_apply]

lemma add_e_apply_ne (r : Pos n) {μ c : Fin 2} (hc : c ≠ μ) : (r + e μ : Pos n) c = r c := by
  simp [e_apply, hc]

lemma add_e_apply_eq (r : Pos n) (μ : Fin 2) : (r + e μ : Pos n) μ = r μ + 1 := by
  simp [e_apply]

lemma g_add_e_ne (a k μ : Fin 2) (r : Pos n) (c : Fin 2) (hc : pi a k c ≠ μ) :
    g a k (r + e μ) c = g a k r c := by
  unfold g; rw [add_e_apply_ne r hc]

lemma gstep_id (a k μ : Fin 2) (r : Pos n) (hμ : μ = k) :
    g a k (r + e μ) = g a k r + e (pi a k μ) := by
  funext c
  by_cases hc : pi a k c = μ
  · have hc' : c = pi a k μ := by rw [← hc, pi_pi]
    rw [Pi.add_apply, e_apply, if_pos hc']
    unfold g; rw [hc, if_pos hμ, if_pos hμ, add_e_apply_eq]
  · rw [g_add_e_ne a k μ r c hc, Pi.add_apply, e_apply, if_neg, add_zero]
    intro hc'; apply hc; rw [hc', pi_pi]

lemma gstep_asc (a k μ : Fin 2) (r : Pos n) (hμ : μ ≠ k) (ha : asc (r μ)) :
    g a k (r + e μ) = g a k r + e (pi a k μ) := by
  funext c
  by_cases hc : pi a k c = μ
  · have hc' : c = pi a k μ := by rw [← hc, pi_pi]
    rw [Pi.add_apply, e_apply, if_pos hc']
    unfold g; rw [hc, if_neg hμ, if_neg hμ, add_e_apply_eq, h_succ_of_asc ha]
  · rw [g_add_e_ne a k μ r c hc, Pi.add_apply, e_apply, if_neg, add_zero]
    intro hc'; apply hc; rw [hc', pi_pi]

lemma gstep_desc (a k μ : Fin 2) (r : Pos n) (hμ : μ ≠ k) (hd : desc (r μ)) :
    g a k r = g a k (r + e μ) + e (pi a k μ) := by
  funext c
  by_cases hc : pi a k c = μ
  · have hc' : c = pi a k μ := by rw [← hc, pi_pi]
    rw [Pi.add_apply, e_apply, if_pos hc']
    unfold g; rw [hc, if_neg hμ, if_neg hμ, add_e_apply_eq, h_of_desc hd]
  · rw [Pi.add_apply, g_add_e_ne a k μ r c hc, e_apply, if_neg, add_zero]
    intro hc'; apply hc; rw [hc', pi_pi]

lemma gstep_flat (a k μ : Fin 2) (r : Pos n) (hμ : μ ≠ k) (hna : ¬ asc (r μ))
    (hnd : ¬ desc (r μ)) : g a k (r + e μ) = g a k r := by
  funext c
  by_cases hc : pi a k c = μ
  · unfold g; rw [hc, if_neg hμ, if_neg hμ, add_e_apply_eq]
    rcases h_step (r μ) with h1 | h1 | h1
    · exact Fin.ext h1
    · exact absurd h1 hna
    · exact absurd h1 hnd
  · exact g_add_e_ne a k μ r c hc

/-- The image of the lattice edge `(μ, r)` in the code: a code edge (direction, base point), or
`none` when the fold collapses it. -/
def pe (a k μ : Fin 2) (r : Pos n) : Option (Fin 2 × Pos n) :=
  if μ = k then some (pi a k μ, g a k r)
  else if asc (r μ) then some (pi a k μ, g a k r)
  else if desc (r μ) then some (pi a k μ, g a k (r + e μ))
  else none

def pull (a k : Fin 2) (A : Coch n) : Coch n := fun μ r =>
  match pe a k μ r with
  | none => 0
  | some x => A x.1 x.2

lemma pull_add (a k : Fin 2) (A B : Coch n) : pull a k (A + B) = pull a k A + pull a k B := by
  funext μ r; simp only [pull, Pi.add_apply]; cases pe a k μ r <;> simp

lemma pull_smul (a k : Fin 2) (c : ZMod 2) (A : Coch n) : pull a k (c • A) = c • pull a k A := by
  funext μ r; simp only [pull, Pi.smul_apply, smul_eq_mul]; cases pe a k μ r <;> simp

lemma pull_sum (a k : Fin 2) {ι : Type} (s : Finset ι) (f : ι → Coch n) :
    pull a k (∑ i ∈ s, f i) = ∑ i ∈ s, pull a k (f i) := by
  funext μ r; simp only [pull, Finset.sum_apply]; cases pe a k μ r <;> simp

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

lemma pull_cobd (a k : Fin 2) (w : Pos n → ZMod 2) :
    pull a k (cobd w) = cobd (fun r => w (g a k r)) := by
  funext μ r
  simp only [pull, pe, cobd]
  split_ifs with h1 h2 h3
  · rw [gstep_id a k μ r h1]
  · rw [gstep_asc a k μ r h1 h2]
  · simp only; rw [← gstep_desc a k μ r h1 h3, add_comm]
  · simp only; rw [gstep_flat a k μ r h1 h2 h3, zmod2_add_self]

/-! ## Line cochains -/

def pc (a : Fin 2) : Fin (n + 2) := if a = 1 then Fin.last (n + 1) else 0

def Xp (a : Fin 2) : Coch n := fun μ p => if μ = a ∧ p a = pc a then 1 else 0

def Lp (k : Fin 2) (t : Fin (n + 2)) : Coch n := fun μ r => if μ = k ∧ r k = t then 1 else 0

lemma zmod2_four (x y : ZMod 2) : x + y + x + y = 0 := by
  fin_cases x <;> fin_cases y <;> decide

lemma isCoc_Lp (k : Fin 2) (t : Fin (n + 2)) : IsCoc (Lp k t : Coch n) := by
  intro μ ν p
  by_cases hμν : μ = ν
  · subst hμν; exact zmod2_four _ _
  · by_cases hμ : μ = k
    · subst hμ
      have hν : ν ≠ μ := Ne.symm hμν
      simp only [Lp, hν, false_and, if_false, add_zero, true_and, add_e_apply_ne p hμν]
      exact zmod2_add_self _
    · by_cases hν : ν = k
      · subst hν
        simp only [Lp, hμ, false_and, if_false, zero_add, true_and, add_e_apply_ne p (Ne.symm hμν)]
        exact zmod2_add_self _
      · simp [Lp, hμ, hν]

lemma pull_Xp_self (a k : Fin 2) : pull a k (Xp a : Coch n) = Lp k (pc a) := by
  funext μ r
  simp only [pull, pe]
  by_cases h1 : μ = k
  · rw [if_pos h1, h1]
    simp only [Xp, Lp, pi_k, true_and]
    unfold g; rw [pi_a, if_pos rfl]
  · have hne : pi a k μ ≠ a := fun h' => h1 (by rw [← pi_pi a k μ, h', pi_a])
    simp only [h1, if_false, Lp, false_and]
    split_ifs <;> simp [Xp, hne]

def Ufold (μ0 : Fin 2) (t : Fin (n + 2)) : Pos n → ZMod 2 :=
  fun r => if t.val < (h (r μ0)).val then 1 else 0

lemma ind_asc (x t : ℕ) :
    (if t < x + 1 then (1 : ZMod 2) else 0) + (if t < x then 1 else 0) = if x = t then 1 else 0 := by
  by_cases h1 : x = t
  · subst h1; simp
  · by_cases h2 : t < x
    · rw [if_pos (by omega), if_pos h2, if_neg h1]; decide
    · rw [if_neg (by omega), if_neg h2, if_neg h1]; decide

lemma ind_desc (x t : ℕ) :
    (if t < x then (1 : ZMod 2) else 0) + (if t < x + 1 then 1 else 0) = if x = t then 1 else 0 := by
  rw [add_comm, ind_asc]

lemma pull_Xp_other (a k a' : Fin 2) (ha : a' ≠ a) :
    pull a k (Xp a' : Coch n) = cobd (Ufold (pi a k a') (pc a')) := by
  have hμ0k : pi a k a' ≠ k := fun h' => ha (by rw [← pi_pi a k a', h', pi_k])
  funext μ r
  simp only [pull, pe, cobd, Ufold]
  by_cases h1 : μ = k
  · have hne : pi a k a' ≠ μ := by rw [h1]; exact hμ0k
    rw [if_pos h1, add_e_apply_ne r hne, zmod2_add_self, h1]
    simp only [Xp, pi_k]
    rw [if_neg]; exact fun h' => ha h'.1.symm
  · rw [if_neg h1]
    by_cases h0 : μ = pi a k a'
    · have hpm : pi a k μ = a' := by rw [h0, pi_pi]
      have hga : ∀ r' : Pos n, g a k r' a' = h (r' μ) := by
        intro r'; unfold g; rw [← h0, if_neg h1]
      rw [← h0, add_e_apply_eq]
      by_cases hA : asc (r μ)
      · rw [if_pos hA]
        simp only [Xp, hpm, true_and, hga]
        unfold asc at hA; rw [hA, ind_asc]
        by_cases hq : h (r μ) = pc a'
        · rw [if_pos hq, if_pos (by rw [hq])]
        · rw [if_neg hq, if_neg (fun h' => hq (Fin.ext h'))]
      · rw [if_neg hA]
        by_cases hD : desc (r μ)
        · rw [if_pos hD]
          simp only [Xp, hpm, true_and, hga, add_e_apply_eq]
          unfold desc at hD; rw [hD, ind_desc]
          by_cases hq : h (r μ + 1) = pc a'
          · rw [if_pos hq, if_pos (by rw [hq])]
          · rw [if_neg hq, if_neg (fun h' => hq (Fin.ext h'))]
        · rw [if_neg hD]
          rcases h_step (r μ) with h2 | h2 | h2
          · rw [h2, zmod2_add_self]
          · exact absurd h2 hA
          · exact absurd h2 hD
    · have hne : pi a k a' ≠ μ := fun h' => h0 h'.symm
      have hpm : pi a k μ ≠ a' := fun h' => h0 (by rw [← h', pi_pi])
      rw [add_e_apply_ne r hne, zmod2_add_self]
      split_ifs <;> simp [Xp, hpm]

lemma cup_Lp (t0 t1 : Fin (n + 2)) : cup (Lp 0 t0) (Lp 1 t1 : Coch n) = 1 := by
  unfold cup
  simp only [Fin.sum_univ_two, sg00, sg01, sg10, sg11, Lp]
  simp only [Fin.reduceEq, false_and, if_false, mul_zero, zero_mul, add_zero, true_and,
    Pi.add_apply, e_apply, if_true]
  rw [Finset.sum_eq_single (![t0, t1] : Pos n)]
  · simp
  · intro b _ hb
    have : ¬ (b 0 = t0 ∧ b 1 = t1) := by
      rintro ⟨h0, h1⟩; apply hb; funext i; fin_cases i <;> simp [h0, h1]
    by_cases h0 : b 0 = t0
    · have h1 : ¬ b 1 = t1 := fun h1 => this ⟨h0, h1⟩
      simp [h0, h1]
    · simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma cup_add1 (A A' B : Coch n) : cup (A + A') B = cup A B + cup A' B := by
  unfold cup; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r _
  rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _
  simp only [Pi.add_apply]; ring

lemma cup_add2 (A B B' : Coch n) : cup A (B + B') = cup A B + cup A B' := by
  unfold cup; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r _
  rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _
  simp only [Pi.add_apply]; ring

lemma cup_smul1 (c : ZMod 2) (A B : Coch n) : cup (c • A) B = c * cup A B := by
  unfold cup; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
  simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma cup_smul2 (c : ZMod 2) (A B : Coch n) : cup A (c • B) = c * cup A B := by
  unfold cup; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
  simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma cup_sum1 {ι : Type} (s : Finset ι) (f : ι → Coch n) (B : Coch n) :
    cup (∑ i ∈ s, f i) B = ∑ i ∈ s, cup (f i) B := by
  induction s using Finset.induction_on with
  | empty => simp [cup]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cup_add1, ih]

lemma cup_sum2 {ι : Type} (s : Finset ι) (A : Coch n) (f : ι → Coch n) :
    cup A (∑ i ∈ s, f i) = ∑ i ∈ s, cup A (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [cup]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cup_add2, ih]

lemma isCoc_pullXp (a k α : Fin 2) : IsCoc (pull a k (Xp α : Coch n)) := by
  by_cases hα : α = a
  · subst hα; rw [pull_Xp_self]; exact isCoc_Lp _ _
  · rw [pull_Xp_other _ _ _ hα]; exact isCoc_cobd _

lemma cup_pullXp (ax : Fin 2 → Fin 2) (α β : Fin 2) :
    cup (pull (ax 0) 0 (Xp α : Coch n)) (pull (ax 1) 1 (Xp β)) =
      if α = ax 0 ∧ β = ax 1 then 1 else 0 := by
  by_cases h0 : α = ax 0
  · by_cases h1 : β = ax 1
    · subst h0 h1; rw [pull_Xp_self, pull_Xp_self, cup_Lp]; simp
    · rw [pull_Xp_other _ _ _ h1, cup_cobd2 _ _ (isCoc_pullXp _ _ _)]
      simp [h1]
  · rw [pull_Xp_other _ _ _ h0, cup_cobd1 _ _ (isCoc_pullXp _ _ _)]
    simp [h0]

theorem lattice_main (ax : Fin 2 → Fin 2) (s : Fin 2 → Fin 2 → ZMod 2)
    (w : Fin 2 → Pos n → ZMod 2) :
    cup (pull (ax 0) 0 (∑ α, s 0 α • Xp α + cobd (w 0)))
      (pull (ax 1) 1 (∑ α, s 1 α • Xp α + cobd (w 1))) = s 0 (ax 0) * s 1 (ax 1) := by
  simp only [pull_add, pull_sum, pull_smul, pull_cobd]
  have hc : ∀ k : Fin 2, IsCoc (∑ α, s k α • pull (ax k) k (Xp α : Coch n)) := fun k =>
    isCoc_sum _ _ (fun α _ => isCoc_smul _ (isCoc_pullXp _ _ _))
  rw [cup_add1, cup_cobd1 _ _ (isCoc_add (hc 1) (isCoc_cobd _)), add_zero, cup_add2,
    cup_cobd2 _ _ (hc 0), add_zero]
  simp only [cup_sum1, cup_sum2, cup_smul1, cup_smul2, cup_pullXp]
  simp [ite_and, Finset.sum_ite_eq', mul_comm, mul_left_comm, mul_assoc]

/-! ## The platform 2D toric code in lattice coordinates -/

open ChainMapHierarchy BasedComplex

def qbv (μ : Fin 2) (p : Pos n) : (tc (n + 2)).ι :=
  if μ = 0 then (Sum.inl (p 0), Sum.inl (p 1)) else (Sum.inr (p 0), Sum.inr (p 1 + 1))

lemma qbv_deg (μ : Fin 2) (p : Pos n) : (tc (n + 2)).deg (qbv μ p) = 0 := by
  fin_cases μ <;> simp [qbv, tc, tensor, ising, BasedComplex.dual]

def qb (μ : Fin 2) (p : Pos n) : (tc (n + 2)).Qubit := ⟨qbv μ p, qbv_deg μ p⟩

def Wv (p : Pos n) : (tc (n + 2)).ι := (Sum.inr (p 0), Sum.inl (p 1))

lemma cyc_eq (i : Fin (n + 2)) : cyc i = i + 1 := by
  unfold cyc; exact finRotate_apply i

lemma succ_ne_self' (i : Fin (n + 2)) : i + 1 ≠ i := by
  intro h'
  have := congrArg Fin.val h'
  rw [val_add_one'] at this
  split_ifs at this <;> omega

lemma self_ne_succ' (i : Fin (n + 2)) : i ≠ i + 1 := fun h' => succ_ne_self' i h'.symm

lemma bd_qbv0 (p : Pos n) (y : (tc (n + 2)).ι) :
    (tc (n + 2)).bd y (qbv 0 p) = (if y = Wv (p + e 0) then 1 else 0) + (if y = Wv p then 1 else 0) := by
  rcases y with ⟨y1 | y1, y2 | y2⟩ <;>
    simp [qbv, Wv, tc, tensor, ising, BasedComplex.dual, cyc_eq, e_apply, Matrix.transpose,
      Matrix.of_apply]
  all_goals (try split_ifs) <;> simp_all [succ_ne_self', self_ne_succ']

lemma bd_qbv1 (p : Pos n) (y : (tc (n + 2)).ι) :
    (tc (n + 2)).bd y (qbv 1 p) = (if y = Wv (p + e 1) then 1 else 0) + (if y = Wv p then 1 else 0) := by
  rcases y with ⟨y1 | y1, y2 | y2⟩ <;>
    simp [qbv, Wv, tc, tensor, ising, BasedComplex.dual, cyc_eq, e_apply, Matrix.transpose,
      Matrix.of_apply]
  all_goals (try split_ifs) <;> (try casesm* _ ∧ _) <;> (try subst_vars) <;>
    (try simp only [succ_ne_self', self_ne_succ', false_and, and_false, IsEmpty.forall_iff] at *) <;>
    simp_all

lemma bd_qbv (μ : Fin 2) (p : Pos n) (y : (tc (n + 2)).ι) :
    (tc (n + 2)).bd y (qbv μ p) = (if y = Wv (p + e μ) then 1 else 0) + (if y = Wv p then 1 else 0) := by
  fin_cases μ
  · exact bd_qbv0 p y
  · exact bd_qbv1 p y

lemma cobd_qbv (w : (tc (n + 2)).ι → ZMod 2) (μ : Fin 2) (p : Pos n) :
    (tc (n + 2)).cobdMap w (qbv μ p) = w (Wv (p + e μ)) + w (Wv p) := by
  simp only [BasedComplex.cobdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, bd_qbv, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma add_one_val_zero_iff (i : Fin (n + 2)) : (i + 1).val = 0 ↔ i = Fin.last (n + 1) := by
  rw [val_add_one']
  by_cases h1 : i.val = n + 1
  · rw [if_pos h1]; simp only [true_iff]; exact Fin.ext (by simp [h1])
  · rw [if_neg h1]
    constructor
    · intro h'; omega
    · intro h'; exact absurd (by rw [h']; simp) h1

lemma add_one_eq_zero_iff' (i : Fin (n + 2)) : i + 1 = 0 ↔ i = Fin.last (n + 1) := by
  rw [Fin.ext_iff, Fin.val_zero]; exact add_one_val_zero_iff i

lemma fin2_cases (α : Fin 2) : α = 0 ∨ α = 1 := by
  fin_cases α <;> simp

lemma xrep_qbv (α μ : Fin 2) (p : Pos n) : tcXrep (n + 2) α (qbv μ p) = Xp α μ p := by
  have h0 : ∀ x, tcXrep (n + 2) 0 x = ind (isEdge0 x.1 ∧ isEdge x.2) := fun x => rfl
  have h1 : ∀ x, tcXrep (n + 2) 1 x = ind (isVert x.1 ∧ isVert0 x.2) := fun x => rfl
  rcases fin2_cases α with rfl | rfl <;> rcases fin2_cases μ with rfl | rfl <;>
    first | rw [h0] | rw [h1]
  all_goals simp [qbv, Xp, ind, isEdge0, isVert, isEdge, isVert0, pc, add_one_val_zero_iff,
      add_one_eq_zero_iff']

lemma ofQ_qbv (u : (tc (n + 2)).Qubit → ZMod 2) (μ : Fin 2) (p : Pos n) :
    (tc (n + 2)).ofQ u (qbv μ p) = u (qb μ p) := by
  unfold BasedComplex.ofQ; rw [dif_pos (qbv_deg μ p)]; rfl

def Ly {N : ℕ} (y : Cfg (Fin N × (tc (n + 2)).Qubit)) (b : Fin N) : Coch n :=
  fun μ p => y (b, qb μ p)

lemma support_rep {N : ℕ} (s : Cfg (Fin N × Fin 2)) (y : Cfg (Fin N × (tc (n + 2)).Qubit))
    (hy : blockLogState (tc (n + 2)) (tcXrep (n + 2)) N s y ≠ 0) (b : Fin N) :
    ∃ w : Pos n → ZMod 2, Ly y b = ∑ α, s (b, α) • Xp α + cobd w := by
  unfold blockLogState at hy
  have hb := Finset.prod_ne_zero_iff.mp hy b (Finset.mem_univ b)
  split_ifs at hb with hc
  · obtain ⟨w0, hw0⟩ := hc.2
    refine ⟨fun p => w0 (Wv p), ?_⟩
    funext μ p
    have h1 := congrFun hw0 (qbv μ p)
    rw [cobd_qbv] at h1
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofQ_qbv,
      xrep_qbv] at h1
    simp only [Ly, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cobd]
    linear_combination -h1
  · exact absurd rfl hb

/-- every qubit is a lattice edge -/
lemma qb_surj (x : (tc (n + 2)).Qubit) : ∃ μ p, x = qb μ p := by
  obtain ⟨⟨x1, x2⟩, hx⟩ := x
  rcases x1 with i | i <;> rcases x2 with j | j
  · exact ⟨0, ![i, j], Subtype.ext (by simp [qb, qbv]; rfl)⟩
  · exfalso; simp [tc, tensor, ising, BasedComplex.dual] at hx
  · exfalso; simp [tc, tensor, ising, BasedComplex.dual] at hx
  · refine ⟨1, ![i, j - 1], Subtype.ext ?_⟩
    simp [qb, qbv]; rfl

lemma pos_ext {p p' : Pos n} (h0 : p 0 = p' 0) (h1 : p 1 = p' 1) : p = p' := by
  funext i; fin_cases i
  · exact h0
  · exact h1

lemma qb_inj {μ μ' : Fin 2} {p p' : Pos n} (hq : qb μ p = qb μ' p') : μ = μ' ∧ p = p' := by
  have hv : qbv μ p = qbv μ' p' := congrArg Subtype.val hq
  have e1 := congrArg (fun z : (tc (n + 2)).ι => z.1) hv
  have e2 := congrArg (fun z : (tc (n + 2)).ι => z.2) hv
  rcases fin2_cases μ with rfl | rfl <;> rcases fin2_cases μ' with rfl | rfl <;>
    simp [qbv] at e1 e2 ⊢
  all_goals first
    | exact pos_ext (Sum.inl.inj e1) (Sum.inl.inj e2)
    | exact pos_ext (Sum.inr.inj e1) (add_right_cancel (Sum.inr.inj e2))

/-! ## Diagonal `ℤ₄`-phase circuits -/

section Circuit

variable {Q : Type} [Fintype Q]

def lift (a : ZMod 2) : ZMod 4 := (a.val : ZMod 4)

lemma lift_zero : lift 0 = 0 := rfl
lemma lift_one : lift 1 = 1 := rfl

lemma I_pow_mod4 (m : ℕ) : Complex.I ^ (m % 4) = Complex.I ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]

lemma iPow4_add (a b : ZMod 4) : iPow4 (a + b) = iPow4 a * iPow4 b := by
  unfold iPow4; rw [ZMod.val_add, I_pow_mod4, pow_add]

lemma iPow4_zero : iPow4 0 = 1 := by simp [iPow4]
lemma iPow4_one : iPow4 1 = Complex.I := by
  rw [iPow4, show (1 : ZMod 4).val = 1 from rfl, pow_one]
lemma iPow4_two : iPow4 2 = -1 := by
  rw [iPow4, show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]
lemma iPow4_three : iPow4 3 = -Complex.I := by
  rw [iPow4, show (3 : ZMod 4).val = 3 from rfl, pow_succ, Complex.I_sq]; ring

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  exacts [Or.inl rfl, Or.inr rfl]

def dZ (P : Cfg Q → ZMod 4) : Op Q := Matrix.diagonal fun y => iPow4 (P y)

lemma dZ_mul (P P' : Cfg Q → ZMod 4) : dZ P * dZ P' = dZ (P + P') := by
  unfold dZ; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext s; simp [iPow4_add]

lemma dZ_zero : dZ (0 : Cfg Q → ZMod 4) = 1 := by
  unfold dZ; simp [iPow4_zero]

lemma prod_dZ (l : List (Cfg Q → ZMod 4)) : (l.map dZ).prod = dZ l.sum := by
  induction l with
  | nil => simp [dZ_zero]
  | cons a l ih => simp [List.prod_cons, List.sum_cons, ih, dZ_mul]

lemma sgn2_eq_iPow4 (t : ZMod 2) : sgn2 t = iPow4 (2 * lift t) := by
  rcases zmod2_cases t with rfl | rfl
  · simp [sgn2, lift_zero, iPow4_zero]
  · rw [lift_one, mul_one, iPow4_two]; simp [sgn2]

lemma phaseOp_eq_dZ (P : Cfg Q → ZMod 2) : phaseOp P = dZ (fun y => 2 * lift (P y)) := by
  unfold phaseOp dZ; congr 1; funext y; exact sgn2_eq_iPow4 _

lemma sOp_eq_dZ (q : Q) : sOp q = dZ (fun y => lift (y q)) := by
  unfold sOp dZ; congr 1; funext y
  rcases zmod2_cases (y q) with h | h
  · simp only [h, lift_zero, iPow4_zero, if_true]
  · simp only [h, lift_one, iPow4_one, one_ne_zero, if_false]

lemma sdagOp_eq_dZ (q : Q) : sdagOp q = dZ (fun y => 3 * lift (y q)) := by
  unfold sdagOp dZ; congr 1; funext y
  rcases zmod2_cases (y q) with h | h
  · simp only [h, lift_zero, mul_zero, iPow4_zero, if_true]
  · simp only [h, lift_one, mul_one, iPow4_three, one_ne_zero, if_false]

lemma czOp_eq_dZ (q q' : Q) : czOp q q' = dZ (fun y => 2 * lift (y q * y q')) := by
  unfold czOp; exact phaseOp_eq_dZ _

lemma mczOp_single_eq_dZ (q : Q) : mczOp {q} = dZ (fun y => 2 * lift (y q)) := by
  unfold mczOp; rw [phaseOp_eq_dZ]; simp

def circGates (Ls : List (List (Gate Q))) : Prop := True

lemma circuitOp_dZ (Ls : List (List (Gate Q))) (ph : Gate Q → Cfg Q → ZMod 4)
    (h : ∀ L ∈ Ls, ∀ g ∈ L, g.op = dZ (ph g)) :
    circuitOp Ls = dZ ((Ls.map fun L => (L.map ph).sum).sum) := by
  unfold circuitOp
  have hL : ∀ L ∈ Ls, layerOp L = dZ ((L.map ph).sum) := by
    intro L hL'
    unfold layerOp
    rw [← prod_dZ, List.map_map]
    exact congrArg List.prod (List.map_congr_left (fun g hg => by
      simp only [Function.comp_apply, h L hL' g hg]))
  rw [List.map_congr_left hL]
  rw [show Ls.map (fun a => dZ ((a.map ph).sum)) =
      (Ls.map (fun L => (L.map ph).sum)).map dZ by rw [List.map_map]; rfl]
  rw [← List.map_reverse, prod_dZ, List.sum_reverse]

lemma exists_coloring {ι : Type} (supp : ι → Finset Q) (K : ℕ) (S : Finset ι)
    (hS : ∀ i ∈ S, (S.filter (fun j => j ≠ i ∧ ¬ Disjoint (supp i) (supp j))).card ≤ K) :
    ∃ col : ι → Fin (K + 1), ∀ i ∈ S, ∀ j ∈ S, i ≠ j → col i = col j →
      Disjoint (supp i) (supp j) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨col, hcol⟩ := ih (fun i hi => le_trans (Finset.card_le_card (fun j hj => by
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_insert_of_mem hj.1, hj.2⟩))
      (hS i (Finset.mem_insert_of_mem hi)))
    have hNbcard : (S.filter (fun j => ¬ Disjoint (supp a) (supp j))).card ≤ K := by
      refine le_trans (Finset.card_le_card ?_) (hS a (Finset.mem_insert_self a S))
      intro j hj
      simp only [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_insert_of_mem hj.1, fun h' => ha (h' ▸ hj.1), hj.2⟩
    have hlt : ((S.filter (fun j => ¬ Disjoint (supp a) (supp j))).image col).card <
        (Finset.univ : Finset (Fin (K + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_image_le (by omega)
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨fun j => if j = a then c else col j, ?_⟩
    have key : ∀ j ∈ S, c = col j → Disjoint (supp a) (supp j) := by
      intro j hj hcj
      by_contra hdis
      apply hc
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hdis⟩, hcj.symm⟩
    intro i hi j hj hij hcij
    by_cases hia : i = a
    · by_cases hja' : j = a
      · exact absurd (hia.trans hja'.symm) hij
      · have hj' : j ∈ S := (Finset.mem_insert.mp hj).resolve_left hja'
        simp only [if_pos hia, if_neg hja'] at hcij
        rw [hia]; exact key j hj' hcij
    · have hi' : i ∈ S := (Finset.mem_insert.mp hi).resolve_left hia
      by_cases hja' : j = a
      · simp only [if_neg hia, if_pos hja'] at hcij
        rw [hja']; exact (key i hi' hcij.symm).symm
      · have hj' : j ∈ S := (Finset.mem_insert.mp hj).resolve_left hja'
        simp only [if_neg hia, if_neg hja'] at hcij
        exact hcol i hi' j hj' hij hcij

lemma layer_dZ {ι : Type} (supp : ι → Finset Q) (ph : ι → Cfg Q → ZMod 4) (l : List ι) :
    layerOp (l.map fun i => (⟨supp i, dZ (ph i)⟩ : Gate Q)) =
      dZ (fun y => (l.map fun i => ph i y).sum) := by
  induction l with
  | nil => simp only [layerOp, List.map_nil, List.prod_nil, List.sum_nil]; exact dZ_zero.symm
  | cons a l ih =>
    simp only [layerOp, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, dZ_mul]; rfl

/-- A finite family of diagonal gates with bounded conflicts is a bounded-depth circuit. -/
lemma hasDepth_dZ {ι : Type} (G : Gate Q → Prop) (supp : ι → Finset Q)
    (ph : ι → Cfg Q → ZMod 4) (K : ℕ) (S : Finset ι)
    (hG : ∀ i ∈ S, G ⟨supp i, dZ (ph i)⟩)
    (hS' : ∀ i ∈ S, ∀ T : Finset ι, T ⊆ S →
      (∀ j ∈ T, j ≠ i ∧ ¬ Disjoint (supp i) (supp j)) → T.card ≤ K) :
    HasDepthAtMost G (K + 1) (dZ (fun y => ∑ i ∈ S, ph i y)) := by
  have hS : ∀ i ∈ S, (S.filter (fun j => j ≠ i ∧ ¬ Disjoint (supp i) (supp j))).card ≤ K :=
    fun i hi => hS' i hi _ (Finset.filter_subset _ _) (fun j hj => (Finset.mem_filter.mp hj).2)
  obtain ⟨col, hcol⟩ := exists_coloring supp K S hS
  let gate : ι → Gate Q := fun i => ⟨supp i, dZ (ph i)⟩
  let lst : Fin (K + 1) → List ι := fun c => (S.filter (fun i => col i = c)).toList
  let Ls : List (List (Gate Q)) := (Finset.univ : Finset (Fin (K + 1))).toList.map
    (fun c => (lst c).map gate)
  refine ⟨Ls, ?_, by simp [Ls], ?_⟩
  · intro L hL
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hL
    constructor
    · intro g hg
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      exact hG i (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).1
    · rw [List.pairwise_map]
      apply List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList _)
      intro i hi j hj hij
      have hi' := Finset.mem_filter.mp (Finset.mem_toList.mp hi)
      have hj' := Finset.mem_filter.mp (Finset.mem_toList.mp hj)
      exact hcol i hi'.1 j hj'.1 hij (hi'.2.trans hj'.2.symm)
  · have hL : Ls.map layerOp = (Finset.univ : Finset (Fin (K + 1))).toList.map
        (fun c => dZ (fun y => ∑ i ∈ S.filter (fun i => col i = c), ph i y)) := by
      simp only [Ls, List.map_map]
      apply List.map_congr_left
      intro c _
      simp only [Function.comp_apply, gate]
      rw [layer_dZ]
      congr 1; funext y
      simp only [lst]
      rw [← Finset.sum_map_toList]
    unfold circuitOp
    rw [hL, ← List.map_reverse]
    rw [show ((Finset.univ : Finset (Fin (K + 1))).toList.reverse.map
        (fun c => dZ (fun y => ∑ i ∈ S.filter (fun i => col i = c), ph i y))) =
        ((Finset.univ : Finset (Fin (K + 1))).toList.reverse.map
        (fun c => (fun y => ∑ i ∈ S.filter (fun i => col i = c), ph i y))).map dZ by
      rw [List.map_map]; rfl]
    rw [prod_dZ, List.map_reverse, List.sum_reverse]
    congr 1
    rw [Finset.sum_map_toList]
    funext y
    rw [Finset.sum_apply]
    exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (col i)) _

lemma implements_dZ {L : Type} [Fintype L] (st : Cfg L → State Q)
    (P : Cfg Q → ZMod 4) (T : Cfg L → ZMod 4) (hPT : ∀ s y, st s y ≠ 0 → P y = T s) :
    Implements st (dZ P) (dZ T) := by
  intro s
  funext y
  simp only [dZ, Matrix.mulVec_diagonal, Finset.sum_apply, Pi.smul_apply,
    Matrix.diagonal_apply, smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  by_cases hy : st s y = 0
  · simp [hy]
  · rw [hPT s y hy]

end Circuit

def dbl (a : ZMod 2) : ZMod 4 := 2 * lift a

lemma dbl_add (a b : ZMod 2) : dbl (a + b) = dbl a + dbl b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide

lemma dbl_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) : dbl (∑ i ∈ s, f i) = ∑ i ∈ s, dbl (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [dbl, lift_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dbl_add, ih]

/-! ## Fibers of the folds -/

lemma fold_fiber (u : Fin (n + 2)) : (Finset.univ.filter (fun t : Fin (n + 2) => h t = u)).card ≤ 4 := by
  have hsub : (Finset.univ.filter (fun t : Fin (n + 2) => h t = u)).map Fin.valEmbedding ⊆
      {2 * u.val, 2 * u.val + 1, n + 2 - 2 * u.val, n + 1 - 2 * u.val} := by
    intro m hm
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply] at hm
    obtain ⟨t, ht, rfl⟩ := hm
    have h1 := congrArg Fin.val ht
    rw [h_val] at h1; unfold hv at h1
    have h2 := t.isLt
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  calc _ = ((Finset.univ.filter (fun t : Fin (n + 2) => h t = u)).map Fin.valEmbedding).card :=
        (Finset.card_map _).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ 4 := Finset.card_le_four

lemma g_fiber (a k : Fin 2) (p : Pos n) :
    (Finset.univ.filter (fun r : Pos n => g a k r = p)).card ≤ 16 := by
  have hsub : Finset.univ.filter (fun r : Pos n => g a k r = p) ⊆
      Fintype.piFinset (fun ν => Finset.univ.filter
        (fun t : Fin (n + 2) => (if ν = k then t else h t) = p (pi a k ν))) := by
    intro r hr
    rw [Fintype.mem_piFinset]
    intro ν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    have h1 := congrFun hr (pi a k ν)
    unfold g at h1; rw [pi_pi] at h1
    exact h1
  calc _ ≤ _ := Finset.card_le_card hsub
    _ = ∏ ν, (Finset.univ.filter
          (fun t : Fin (n + 2) => (if ν = k then t else h t) = p (pi a k ν))).card :=
        Fintype.card_piFinset _
    _ ≤ ∏ _ν : Fin 2, 4 := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro ν _
        by_cases hν : ν = k
        · simp only [hν, if_true]
          refine le_trans (Finset.card_le_one.mpr ?_) (by norm_num)
          intro x hx x' hx'
          simp only [Finset.mem_filter] at hx hx'
          exact hx.2.trans hx'.2.symm
        · simp only [hν, if_false]; exact fold_fiber _
    _ = 16 := by simp

lemma shift_card (v : Pos n) (P : Pos n → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun r => P (r + v))).card = (Finset.univ.filter P).card := by
  apply Finset.card_bij (fun r _ => r + v)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr
  · intro r1 _ r2 _ h'; exact add_right_cancel h'
  · intro s hs
    refine ⟨s - v, ?_, by abel⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rwa [sub_add_cancel]

lemma pe_fiber (a k μ : Fin 2) (x : Fin 2 × Pos n) :
    (Finset.univ.filter (fun r : Pos n => pe a k μ r = some x)).card ≤ 32 := by
  have hsub : Finset.univ.filter (fun r : Pos n => pe a k μ r = some x) ⊆
      Finset.univ.filter (fun r => g a k r = x.2) ∪
        Finset.univ.filter (fun r => g a k (r + e μ) = x.2) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hr ⊢
    unfold pe at hr
    split_ifs at hr
    · left; rw [← Option.some.inj hr]
    · left; rw [← Option.some.inj hr]
    · right; rw [← Option.some.inj hr]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 16 + 16 := by
        apply Nat.add_le_add (g_fiber a k x.2)
        calc _ = (Finset.univ.filter (fun r => g a k r = x.2)).card := by
              convert shift_card (e μ) (fun r => g a k r = x.2)
          _ ≤ 16 := g_fiber a k x.2
    _ = 32 := by norm_num

def qo (o : Option (Fin 2 × Pos n)) : (tc (n + 2)).Qubit :=
  match o with
  | some x => qb x.1 x.2
  | none => qb 0 0

/-- number of lattice edges `(μf j, pos (r, j))` (over `r` and `j : Fin m`) whose image is a
given qubit -/
lemma slot_count {N m : ℕ} (a k : Fin 2) (μf : Fin m → Fin 2) (pos : Pos n × Fin m → Pos n)
    (vf : Fin m → Pos n) (hpos : ∀ i, pos i = i.1 + vf i.2) (b : Fin N)
    (q : Fin N × (tc (n + 2)).Qubit) :
    (Finset.univ.filter (fun i : Pos n × Fin m =>
      (pe a k (μf i.2) (pos i)).isSome ∧ (b, qo (pe a k (μf i.2) (pos i))) = q)).card ≤ 32 * m := by
  set Xq := Finset.univ.filter (fun x : Fin 2 × Pos n => qb x.1 x.2 = q.2) with hXq
  have hX : Xq.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx x' hx'
    simp only [hXq, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    have := qb_inj (hx.trans hx'.symm)
    exact Prod.ext this.1 this.2
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  calc _ ≤ ∑ _jj : Fin m, 32 := by
        apply Finset.sum_le_sum
        intro jj _
        rw [← Finset.card_filter]
        refine le_trans (Finset.card_le_card (t := Xq.biUnion (fun x => Finset.univ.filter
          (fun r => pe a k (μf jj) (r + vf jj) = some x))) ?_) ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          rw [Finset.mem_biUnion]
          obtain ⟨hs, hq⟩ := hr
          obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
          refine ⟨x, ?_, ?_⟩
          · simp only [hXq, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hx] at hq
            exact (congrArg Prod.snd hq)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← hpos (r, jj)]; exact hx
        · calc _ ≤ ∑ x ∈ Xq, (Finset.univ.filter
                (fun r => pe a k (μf jj) (r + vf jj) = some x)).card := Finset.card_biUnion_le
            _ ≤ ∑ _x ∈ Xq, 32 := by
                apply Finset.sum_le_sum
                intro x _
                calc _ = (Finset.univ.filter (fun r => pe a k (μf jj) r = some x)).card := by
                      convert shift_card (vf jj) (fun r => pe a k (μf jj) r = some x)
                  _ ≤ 32 := pe_fiber a k (μf jj) x
            _ = Xq.card * 32 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 1 * 32 := Nat.mul_le_mul_right _ hX
            _ = 32 := by norm_num
    _ = 32 * m := by simp [mul_comm]

/-! ## Logical `CZ` from the folded cup product -/

section CZ

variable {N : ℕ} (ax : Fin 2 → Fin 2) (bl : Fin 2 → Fin N)

def pk0 (i : Pos n × Fin 2) : Option (Fin 2 × Pos n) := pe (ax 0) 0 (sg i.2 0) i.1
def pk1 (i : Pos n × Fin 2) : Option (Fin 2 × Pos n) := pe (ax 1) 1 (sg i.2 1) (i.1 + e (sg i.2 0))

def Q0 (i : Pos n × Fin 2) : Fin N × (tc (n + 2)).Qubit := (bl 0, qo (pk0 ax i))
def Q1 (i : Pos n × Fin 2) : Fin N × (tc (n + 2)).Qubit := (bl 1, qo (pk1 ax i))

def GS : Finset (Pos n × Fin 2) :=
  Finset.univ.filter (fun i => (pk0 ax i).isSome ∧ (pk1 ax i).isSome)

def gsupp (i : Pos n × Fin 2) : Finset (Fin N × (tc (n + 2)).Qubit) := {Q0 ax bl i, Q1 ax bl i}

def optv (b : Fin N) (y : Cfg (Fin N × (tc (n + 2)).Qubit)) (o : Option (Fin 2 × Pos n)) :
    ZMod 2 :=
  match o with
  | none => 0
  | some x => y (b, qb x.1 x.2)

lemma optv_mul2 (b0 b1 : Fin N) (y : Cfg (Fin N × (tc (n + 2)).Qubit))
    (o0 o1 : Option (Fin 2 × Pos n)) :
    optv b0 y o0 * optv b1 y o1 =
      if o0.isSome ∧ o1.isSome then y (b0, qo o0) * y (b1, qo o1) else 0 := by
  cases o0 <;> cases o1 <;> simp [optv, qo]

lemma pull_Ly (a k : Fin 2) (y : Cfg (Fin N × (tc (n + 2)).Qubit)) (b : Fin N) (μ : Fin 2)
    (r : Pos n) : pull a k (Ly y b) μ r = optv b y (pe a k μ r) := rfl

lemma phys_poly (y : Cfg (Fin N × (tc (n + 2)).Qubit)) :
    cup (pull (ax 0) 0 (Ly y (bl 0))) (pull (ax 1) 1 (Ly y (bl 1))) =
      ∑ i ∈ GS (n := n) ax, y (Q0 ax bl i) * y (Q1 ax bl i) := by
  unfold cup
  rw [← Fintype.sum_prod_type' (f := fun r j => pull (ax 0) 0 (Ly y (bl 0)) (sg j 0) r *
      pull (ax 1) 1 (Ly y (bl 1)) (sg j 1) (r + e (sg j 0)))]
  unfold GS
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  rintro ⟨r, j⟩ _
  simp only [pull_Ly, optv_mul2, Q0, Q1, pk0, pk1]
  exact if_congr Iff.rfl rfl rfl

lemma conflict_bound (i : Pos n × Fin 2) :
    ((GS ax).filter (fun j => j ≠ i ∧ ¬ Disjoint (gsupp ax bl i) (gsupp ax bl j))).card ≤ 256 := by
  let F : Fin N × (tc (n + 2)).Qubit → Finset (Pos n × Fin 2) := fun q =>
    (Finset.univ.filter (fun j => (pk0 ax j).isSome ∧ Q0 ax bl j = q)) ∪
    (Finset.univ.filter (fun j => (pk1 ax j).isSome ∧ Q1 ax bl j = q))
  have hF : ∀ q, (F q).card ≤ 128 := by
    intro q
    have c0 := slot_count (ax 0) 0 (fun jj => sg jj 0) (fun i => i.1) (fun _ => 0)
      (fun i => by simp) (bl 0) q
    have c1 := slot_count (ax 1) 1 (fun jj => sg jj 1) (fun i => i.1 + e (sg i.2 0))
      (fun jj => e (sg jj 0)) (fun i => rfl) (bl 1) q
    calc (F q).card ≤ _ := Finset.card_union_le _ _
      _ ≤ 32 * 2 + 32 * 2 := Nat.add_le_add c0 c1
      _ = 128 := by norm_num
  have hsub : (GS ax).filter (fun j => j ≠ i ∧ ¬ Disjoint (gsupp ax bl i) (gsupp ax bl j)) ⊆
      (gsupp ax bl i).biUnion F := by
    intro j hj
    simp only [Finset.mem_filter] at hj
    obtain ⟨hjS, _, hdis⟩ := hj
    simp only [GS, Finset.mem_filter, Finset.mem_univ, true_and] at hjS
    obtain ⟨q, hqi, hqj⟩ := Finset.not_disjoint_iff.mp hdis
    rw [Finset.mem_biUnion]
    refine ⟨q, hqi, ?_⟩
    simp only [gsupp, Finset.mem_insert, Finset.mem_singleton] at hqj
    simp only [F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hqj with h' | h'
    · exact Or.inl ⟨hjS.1, h'.symm⟩
    · exact Or.inr ⟨hjS.2, h'.symm⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ gsupp ax bl i, (F q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ gsupp ax bl i, 128 := Finset.sum_le_sum (fun q _ => hF q)
    _ = (gsupp ax bl i).card * 128 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * 128 := Nat.mul_le_mul_right _ Finset.card_le_two
    _ = 256 := by norm_num

end CZ

lemma czzGate {Q : Type} [Fintype Q] (a b : Q) :
    IsCZGate (⟨{a, b}, dZ (fun y => dbl (y a * y b))⟩ : Gate Q) ∨
      IsZGate (⟨{a, b}, dZ (fun y => dbl (y a * y b))⟩ : Gate Q) := by
  by_cases hab : a = b
  · subst hab
    right
    refine ⟨a, ?_⟩
    rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self a), mczOp_single_eq_dZ]
    congr 2; funext y; rw [zmod2_mul_self]; rfl
  · left
    refine ⟨a, b, hab, ?_⟩
    rw [czOp_eq_dZ]; rfl

theorem main_cz (n N : ℕ) (q q' : Fin N × Fin 2) :
    ∃ U : Op (Fin N × (tc (n + 2)).Qubit),
      HasDepthAtMost (fun g => IsCZGate g ∨ IsZGate g) 257 U ∧
      Implements (blockLogState (tc (n + 2)) (tcXrep (n + 2)) N) U (czOp q q') := by
  let ax : Fin 2 → Fin 2 := ![q.2, q'.2]
  let bl : Fin 2 → Fin N := ![q.1, q'.1]
  refine ⟨dZ (fun y => ∑ i ∈ GS (n := n) ax, dbl (y (Q0 ax bl i) * y (Q1 ax bl i))),
    hasDepth_dZ _ (gsupp ax bl) (fun i y => dbl (y (Q0 ax bl i) * y (Q1 ax bl i))) 256 (GS ax)
      (fun i _ => by unfold gsupp; convert czzGate (Q0 ax bl i) (Q1 ax bl i))
      (fun i _ T hT hTi => le_trans (Finset.card_le_card (fun j hj =>
        Finset.mem_filter.mpr ⟨hT hj, hTi j hj⟩)) (conflict_bound ax bl i)), ?_⟩
  rw [czOp_eq_dZ]
  apply implements_dZ
  intro s y hy
  choose W hW using support_rep s y hy
  rw [← dbl_sum, ← phys_poly ax bl y]
  have e0 : Ly y (bl 0) = ∑ α, s (bl 0, α) • Xp α + cobd (W (bl 0)) := hW (bl 0)
  have e1 : Ly y (bl 1) = ∑ α, s (bl 1, α) • Xp α + cobd (W (bl 1)) := hW (bl 1)
  have hm := lattice_main ax (fun k α => s (bl k, α)) (fun k => W (bl k))
  try simp only at hm
  rw [e0, e1, hm]
  rfl

/-! ## The `ℤ₄` quadratic form of the fold-transversal `S` gate -/

def swp (p : Pos n) : Pos n := ![p 1, p 0]

lemma swp_add (p q : Pos n) : swp (p + q) = swp p + swp q := by
  funext i; fin_cases i <;> simp [swp]

lemma swp_e0 : swp (e 0 : Pos n) = e 1 := by
  funext i; fin_cases i <;> simp [swp, e_apply]

lemma swp_e1 : swp (e 1 : Pos n) = e 0 := by
  funext i; fin_cases i <;> simp [swp, e_apply]

lemma swp_swp (p : Pos n) : swp (swp p) = p := by
  funext i; fin_cases i <;> simp [swp]

def swpEquiv : Pos n ≃ Pos n := ⟨swp, swp, swp_swp, swp_swp⟩

/-- the pairs `u < v` -/
def ltPairs : Finset (Pos n) := Finset.univ.filter (fun p => p 0 < p 1)

def diagP (t : Fin (n + 2)) : Pos n := ![t, t]

/-- `Q₀(A) = Σ_t (Ã_H(t,t) - Ã_V(t,t)) + 2 Σ_{u<v} (A_H(u,v) A_H(v,u) + A_V(u,v) A_V(v,u))` -/
def Qz (A : Coch n) : ZMod 4 :=
  (∑ t, (lift (A 0 (diagP t)) + 3 * lift (A 1 (diagP t + e 0)))) +
    ∑ p ∈ ltPairs, (dbl (A 0 p * A 0 (swp p)) + dbl (A 1 (p + e 0) * A 1 (swp p + e 0)))

def bil (A B : Coch n) : ZMod 2 :=
  ∑ p, (A 0 p * B 0 (swp p) + A 1 (p + e 0) * B 1 (swp p + e 0))

lemma lift_add (a b : ZMod 2) : lift (a + b) = lift a + lift b + dbl (a * b) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide

lemma three_lift_add (a b : ZMod 2) :
    3 * lift (a + b) = 3 * lift a + 3 * lift b + dbl (a * b) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide

/-- symmetric splitting of a sum over all pairs into `u < v`, `u > v` and the diagonal -/
lemma pair_split (f : Pos n → ZMod 2) :
    ∑ p, f p = (∑ p ∈ ltPairs, (f p + f (swp p))) + ∑ t, f (diagP t) := by
  have h1 : ∑ p, f p = (∑ p ∈ (ltPairs : Finset (Pos n)), f p) +
      (∑ p ∈ Finset.univ.filter (fun p : Pos n => p 1 < p 0), f p) +
      ∑ p ∈ Finset.univ.filter (fun p : Pos n => p 0 = p 1), f p := by
    rw [ltPairs, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Pos n => p 0 < p 1)]
    rw [add_assoc]; congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun p : Pos n => ¬ p 0 < p 1)
      (fun p : Pos n => p 1 < p 0)]
    rw [Finset.filter_filter, Finset.filter_filter]
    congr 1
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨not_lt.mpr (le_of_lt h), h⟩
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      · intro h; exact ⟨by rw [h]; exact lt_irrefl _, by rw [h]; exact lt_irrefl _⟩
  have h2 : ∑ p ∈ Finset.univ.filter (fun p : Pos n => p 1 < p 0), f p =
      ∑ p ∈ (ltPairs : Finset (Pos n)), f (swp p) := by
    apply Finset.sum_nbij' swp swp
    · intro p hp; simp only [ltPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [swp] using hp
    · intro p hp; simp only [ltPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [swp] using hp
    · intro p _; exact swp_swp p
    · intro p _; exact swp_swp p
    · intro p _; rw [swp_swp]
  have h3 : ∑ p ∈ Finset.univ.filter (fun p : Pos n => p 0 = p 1), f p = ∑ t, f (diagP t) := by
    apply Finset.sum_nbij' (fun p => p 0) diagP
    · intro p _; exact Finset.mem_univ _
    · intro t _; simp [diagP]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact pos_ext (by simp [diagP]) (by simp [diagP, hp])
    · intro t _; simp [diagP]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      congr 1; exact pos_ext (by simp [diagP]) (by simp [diagP, hp])
  rw [h1, h2, h3, Finset.sum_add_distrib]

lemma Qz_add (A B : Coch n) : Qz (A + B) = Qz A + Qz B + dbl (bil A B) := by
  have hb : bil A B = (∑ p ∈ ltPairs, ((A 0 p * B 0 (swp p) + A 1 (p + e 0) * B 1 (swp p + e 0)) +
      (A 0 (swp p) * B 0 (swp (swp p)) + A 1 (swp p + e 0) * B 1 (swp (swp p) + e 0)))) +
      ∑ t, (A 0 (diagP t) * B 0 (swp (diagP t)) + A 1 (diagP t + e 0) * B 1 (swp (diagP t) + e 0)) :=
    pair_split _
  have hsd : ∀ t : Fin (n + 2), swp (diagP t) = (diagP t : Pos n) := by
    intro t; funext i; fin_cases i <;> simp [swp, diagP]
  simp only [swp_swp, hsd] at hb
  rw [hb, dbl_add, dbl_sum, dbl_sum]
  unfold Qz
  simp only [Pi.add_apply]
  have e1 : ∀ t : Fin (n + 2), lift (A 0 (diagP t) + B 0 (diagP t)) +
      3 * lift (A 1 (diagP t + e 0) + B 1 (diagP t + e 0)) =
      (lift (A 0 (diagP t)) + 3 * lift (A 1 (diagP t + e 0))) +
      (lift (B 0 (diagP t)) + 3 * lift (B 1 (diagP t + e 0))) +
      dbl (A 0 (diagP t) * B 0 (diagP t) + A 1 (diagP t + e 0) * B 1 (diagP t + e 0)) := by
    intro t; rw [lift_add, three_lift_add, dbl_add]; ring
  have e2 : ∀ p : Pos n, dbl ((A 0 p + B 0 p) * (A 0 (swp p) + B 0 (swp p))) +
      dbl ((A 1 (p + e 0) + B 1 (p + e 0)) * (A 1 (swp p + e 0) + B 1 (swp p + e 0))) =
      (dbl (A 0 p * A 0 (swp p)) + dbl (A 1 (p + e 0) * A 1 (swp p + e 0))) +
      (dbl (B 0 p * B 0 (swp p)) + dbl (B 1 (p + e 0) * B 1 (swp p + e 0))) +
      dbl ((A 0 p * B 0 (swp p) + A 1 (p + e 0) * B 1 (swp p + e 0)) +
        (A 0 (swp p) * B 0 p + A 1 (swp p + e 0) * B 1 (p + e 0))) := by
    intro p
    rw [show (A 0 p + B 0 p) * (A 0 (swp p) + B 0 (swp p)) = A 0 p * A 0 (swp p) +
      B 0 p * B 0 (swp p) + (A 0 p * B 0 (swp p) + A 0 (swp p) * B 0 p) by ring]
    rw [show (A 1 (p + e 0) + B 1 (p + e 0)) * (A 1 (swp p + e 0) + B 1 (swp p + e 0)) =
      A 1 (p + e 0) * A 1 (swp p + e 0) + B 1 (p + e 0) * B 1 (swp p + e 0) +
      (A 1 (p + e 0) * B 1 (swp p + e 0) + A 1 (swp p + e 0) * B 1 (p + e 0)) by ring]
    simp only [dbl_add]; ring
  simp only [e1, e2, Finset.sum_add_distrib]
  ring

lemma bil_cobd (Y : Coch n) (hY : IsCoc Y) (w : Pos n → ZMod 2) : bil Y (cobd w) = 0 := by
  unfold bil cobd
  have T2 : ∑ p : Pos n, Y 0 p * w (swp p) = ∑ q, Y 0 (q + e 1) * w (swp q + e 0) := by
    rw [← shift_sum (e 1) (fun p => Y 0 p * w (swp p))]
    apply Finset.sum_congr rfl; intro q _; rw [swp_add, swp_e1]
  have T3 : ∑ p : Pos n, Y 1 (p + e 0) * w (swp p + e 0 + e 1) = ∑ q, Y 1 q * w (swp q + e 0) := by
    rw [← shift_sum (e 0) (fun q => Y 1 q * w (swp q + e 0))]
    apply Finset.sum_congr rfl; intro q _
    rw [swp_add, swp_e0, show swp q + e 1 + e 0 = swp q + e 0 + e 1 by abel]
  calc ∑ p, (Y 0 p * (w (swp p + e 0) + w (swp p)) +
        Y 1 (p + e 0) * (w (swp p + e 0 + e 1) + w (swp p + e 0)))
      = (∑ p, Y 0 p * w (swp p + e 0)) + (∑ p, Y 0 p * w (swp p)) +
        (∑ p, Y 1 (p + e 0) * w (swp p + e 0 + e 1)) + ∑ p, Y 1 (p + e 0) * w (swp p + e 0) := by
        simp only [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro p _; ring
    _ = ∑ q, w (swp q + e 0) * (Y 0 q + Y 0 (q + e 1) + Y 1 q + Y 1 (q + e 0)) := by
        rw [T2, T3]; simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro p _; ring
    _ = 0 := by
        apply Finset.sum_eq_zero; intro q _; rw [hY 0 1 q, mul_zero]

def dlt (p : Pos n) : Pos n → ZMod 2 := fun q => if q = p then 1 else 0

lemma dlt_mul (p x x' : Pos n) (h : x ≠ x') : dlt p x * dlt p x' = 0 := by
  unfold dlt; split_ifs with h1 h2 <;> simp_all

lemma e0_ne (p : Pos n) : p + e 0 ≠ p := by
  intro h; have h0 := congrFun h 0
  simp only [Pi.add_apply, e_apply, if_pos rfl] at h0
  exact succ_ne_self' _ h0

lemma e1_ne (p : Pos n) : p + e 1 ≠ p := by
  intro h; have h0 := congrFun h 1
  simp only [Pi.add_apply, e_apply, if_pos rfl] at h0
  exact succ_ne_self' _ h0

lemma diag_e (t : Fin (n + 2)) : diagP t + e 0 + e 1 = (diagP (t + 1) : Pos n) := by
  funext i; fin_cases i <;> simp only [Pi.add_apply, e_apply, diagP] <;> simp

lemma sum_succ_fin (f : Fin (n + 2) → ZMod 4) : ∑ t, f (t + 1) = ∑ t, f t :=
  Equiv.sum_comp (Equiv.addRight 1) f

lemma dbl_zero : dbl 0 = 0 := rfl

lemma swp_ne_aux (p x x' : Pos n) (hp : p 0 ≠ p 1) (hx : x = x' → p 0 = p 1) : x ≠ x' :=
  fun h => hp (hx h)

lemma coord_eq {x x' : Pos n} (h : x = x') : x 0 = x' 0 ∧ x 1 = x' 1 :=
  ⟨congrFun h 0, congrFun h 1⟩

lemma Qz_star (p : Pos n) : Qz (cobd (dlt p)) = 0 := by
  unfold Qz
  have h4 : (4 : ZMod 4) = 0 := rfl
  have hA : ∀ t : Fin (n + 2), lift (cobd (dlt p) 0 (diagP t)) + 3 * lift (cobd (dlt p) 1 (diagP t + e 0)) =
      lift (dlt p (diagP t)) + 3 * lift (dlt p (diagP (t + 1))) := by
    intro t
    simp only [cobd]
    rw [lift_add, three_lift_add, dlt_mul p _ _ (e0_ne _), dlt_mul p _ _ (e1_ne _), diag_e, dbl_zero]
    linear_combination (lift (dlt p (diagP t + e 0))) * h4
  have hB : ∀ q ∈ (ltPairs : Finset (Pos n)), dbl (cobd (dlt p) 0 q * cobd (dlt p) 0 (swp q)) +
      dbl (cobd (dlt p) 1 (q + e 0) * cobd (dlt p) 1 (swp q + e 0)) = 0 := by
    intro q hq
    simp only [ltPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hq' : q 0 ≠ q 1 := ne_of_lt hq
    simp only [cobd]
    have n1 : q + e 0 ≠ swp q + e 0 := swp_ne_aux q _ _ hq' (fun h => by
      have := coord_eq (add_right_cancel h); simpa [swp] using this.1)
    have n2 : q + e 0 ≠ swp q := swp_ne_aux q _ _ hq' (fun h => by
      have := coord_eq h; simp [swp, e_apply] at this; exact this.2.symm)
    have n3 : q ≠ swp q + e 0 := swp_ne_aux q _ _ hq' (fun h => by
      have := coord_eq h; simp [swp, e_apply] at this; exact this.2.symm)
    have n4 : q ≠ swp q := swp_ne_aux q _ _ hq' (fun h => by
      have := coord_eq h; simpa [swp] using this.1)
    have n5 : q + e 0 + e 1 ≠ swp q + e 0 + e 1 := swp_ne_aux q _ _ hq' (fun h => by
      have := coord_eq (add_right_cancel (add_right_cancel h)); simpa [swp] using this.1)
    have n6 : q + e 0 + e 1 ≠ swp q + e 0 := swp_ne_aux q _ _ hq' (fun h => by
      have := coord_eq h; simp [swp, e_apply] at this
      first | exact this.1 | exact add_right_cancel this.1)
    have n7 : q + e 0 ≠ swp q + e 0 + e 1 := swp_ne_aux q _ _ hq' (fun h => by
      have := coord_eq h; simp [swp, e_apply] at this
      first | exact this.1 | exact add_right_cancel this.1)
    rw [add_mul, mul_add, mul_add, dlt_mul p _ _ n1, dlt_mul p _ _ n2, dlt_mul p _ _ n3,
      dlt_mul p _ _ n4]
    rw [add_mul, mul_add, mul_add, dlt_mul p _ _ n5, dlt_mul p _ _ n6, dlt_mul p _ _ n7,
      dlt_mul p _ _ n1]
    simp [dbl_zero]
  rw [Finset.sum_congr rfl (fun t _ => hA t), Finset.sum_congr rfl hB, Finset.sum_add_distrib,
    sum_succ_fin (fun t => 3 * lift (dlt p (diagP t))), ← Finset.mul_sum]
  simp only [Finset.sum_const_zero, add_zero]
  linear_combination (∑ t, lift (dlt p (diagP t))) * h4

lemma Qz_zero : Qz (0 : Coch n) = 0 := by
  simp [Qz, lift_zero, dbl_zero]

lemma cobd_add (u v : Pos n → ZMod 2) : cobd (u + v) = cobd u + cobd v := by
  funext μ p; simp only [cobd, Pi.add_apply]; ring

lemma cobd_smul (c : ZMod 2) (u : Pos n → ZMod 2) : cobd (c • u) = c • cobd u := by
  funext μ p; simp only [cobd, Pi.smul_apply, smul_eq_mul]; ring

lemma cobd_zero : cobd (0 : Pos n → ZMod 2) = 0 := by
  funext μ p; simp [cobd]

lemma Qz_cobd (w : Pos n → ZMod 2) : Qz (cobd w) = 0 := by
  have hw : w = ∑ p ∈ (Finset.univ : Finset (Pos n)), w p • dlt p := by
    funext q; simp [Finset.sum_apply, dlt]
  rw [hw]
  induction (Finset.univ : Finset (Pos n)) using Finset.induction_on with
  | empty => simp [cobd_zero, Qz_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, cobd_add, Qz_add, ih, bil_cobd _ (isCoc_cobd _), dbl_zero, cobd_smul]
    rcases zmod2_cases (w a) with h | h <;> rw [h]
    · simp [Qz_zero]
    · rw [one_smul, Qz_star]; simp

lemma Qz_Lp0 (t : Fin (n + 2)) : Qz (Lp 0 t : Coch n) = 1 := by
  unfold Qz
  have hB : ∀ q ∈ (ltPairs : Finset (Pos n)), dbl ((Lp 0 t : Coch n) 0 q * Lp 0 t 0 (swp q)) +
      dbl ((Lp 0 t : Coch n) 1 (q + e 0) * Lp 0 t 1 (swp q + e 0)) = 0 := by
    intro q hq
    simp only [ltPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [Lp, swp]
    by_cases h1 : q 0 = t
    · have : ¬ (q 1 = t) := fun h2 => (ne_of_lt hq) (h1.trans h2.symm)
      simp [h1, this, dbl_zero]
    · simp [h1, dbl_zero]
  rw [Finset.sum_congr rfl hB]
  have hD : ∀ x : Fin (n + 2), lift ((Lp 0 t : Coch n) 0 (diagP x)) +
      3 * lift ((Lp 0 t : Coch n) 1 (diagP x + e 0)) = if x = t then 1 else 0 := by
    intro x
    have h1 : (Lp 0 t : Coch n) 1 (diagP x + e 0) = 0 := by simp [Lp]
    have h2 : (Lp 0 t : Coch n) 0 (diagP x) = if x = t then 1 else 0 := by simp [Lp, diagP]
    rw [h1, h2, lift_zero, mul_zero, add_zero]; split_ifs <;> rfl
  rw [Finset.sum_congr rfl (fun x _ => hD x)]
  simp

lemma isCoc_Lp_smul (c : ZMod 2) (k : Fin 2) (t : Fin (n + 2)) : IsCoc (c • (Lp k t : Coch n)) :=
  isCoc_smul c (isCoc_Lp k t)

lemma Qz_smul_Lp0 (c : ZMod 2) (t : Fin (n + 2)) : Qz (c • (Lp 0 t : Coch n)) = lift c := by
  rcases zmod2_cases c with rfl | rfl
  · rw [zero_smul, Qz_zero]; rfl
  · rw [one_smul, Qz_Lp0]; rfl

theorem lattice_S (a : Fin 2) (s : Fin 2 → ZMod 2) (w : Pos n → ZMod 2) :
    Qz (pull a 0 (∑ α, s α • Xp α + cobd w)) = lift (s a) := by
  simp only [pull_add, pull_sum, pull_smul, pull_cobd, Fin.sum_univ_two]
  have key : ∀ A : Coch n, IsCoc A → ∀ W, Qz (A + cobd W) = Qz A := by
    intro A hA W
    rw [Qz_add, Qz_cobd, bil_cobd A hA, dbl_zero]; ring
  rcases fin2_cases a with rfl | rfl
  · rw [pull_Xp_self, pull_Xp_other 0 0 1 (by decide)]
    rw [show s 0 • Lp 0 (pc 0) + s 1 • cobd (Ufold (pi 0 0 1) (pc 1)) + cobd (fun r => w (g 0 0 r)) =
      s 0 • (Lp 0 (pc 0) : Coch n) + cobd (s 1 • Ufold (pi 0 0 1) (pc 1) + fun r => w (g 0 0 r)) by
      rw [cobd_add, cobd_smul]; abel]
    rw [key _ (isCoc_Lp_smul _ _ _), Qz_smul_Lp0]
  · rw [pull_Xp_self, pull_Xp_other 1 0 0 (by decide)]
    rw [show s 0 • cobd (Ufold (pi 1 0 0) (pc 0)) + s 1 • Lp 0 (pc 1) + cobd (fun r => w (g 1 0 r)) =
      s 1 • (Lp 0 (pc 1) : Coch n) + cobd (s 0 • Ufold (pi 1 0 0) (pc 0) + fun r => w (g 1 0 r)) by
      rw [cobd_add, cobd_smul]; abel]
    rw [key _ (isCoc_Lp_smul _ _ _), Qz_smul_Lp0]

/-! ## Generic circuit bookkeeping -/

lemma hasDepth_mul {Q : Type} [Fintype Q] (G : Gate Q → Prop) (D1 D2 : ℕ) (U1 U2 : Op Q)
    (h1 : HasDepthAtMost G D1 U1) (h2 : HasDepthAtMost G D2 U2) :
    HasDepthAtMost G (D1 + D2) (U2 * U1) := by
  obtain ⟨L1, hL1, hl1, rfl⟩ := h1
  obtain ⟨L2, hL2, hl2, rfl⟩ := h2
  refine ⟨L1 ++ L2, ?_, by simp; omega, ?_⟩
  · intro L hL
    rcases List.mem_append.mp hL with h | h
    · exact hL1 L h
    · exact hL2 L h
  · simp [circuitOp, List.map_append, List.reverse_append, List.prod_append]

lemma hasDepth_mono {Q : Type} [Fintype Q] (G : Gate Q → Prop) (D D' : ℕ) (U : Op Q)
    (h : HasDepthAtMost G D U) (hD : D ≤ D') : HasDepthAtMost G D' U := by
  obtain ⟨L, hL, hl, rfl⟩ := h
  exact ⟨L, hL, le_trans hl hD, rfl⟩

lemma conflict_pair {ι Q : Type} (S : Finset ι) (supp : ι → Finset Q) (f1 f2 : ι → Q)
    (hsupp : ∀ i, ∀ x ∈ supp i, x = f1 i ∨ x = f2 i) (M : ℕ)
    (hf1 : ∀ q (T : Finset ι), T ⊆ S → (∀ j ∈ T, f1 j = q) → T.card ≤ M)
    (hf2 : ∀ q (T : Finset ι), T ⊆ S → (∀ j ∈ T, f2 j = q) → T.card ≤ M) (i : ι) :
    ∀ T : Finset ι, T ⊆ S → (∀ j ∈ T, j ≠ i ∧ ¬ Disjoint (supp i) (supp j)) → T.card ≤ 4 * M := by
  classical
  intro T hTS hT
  have hsub : T ⊆ (({f1 i, f2 i} : Finset Q).biUnion (fun q => T.filter (fun j => f1 j = q) ∪
        T.filter (fun j => f2 j = q))) := by
    intro j hj
    obtain ⟨_, hdis⟩ := hT j hj
    obtain ⟨q, hqi, hqj⟩ := Finset.not_disjoint_iff.mp hdis
    rw [Finset.mem_biUnion]
    refine ⟨q, ?_, ?_⟩
    · rcases hsupp i q hqi with h' | h' <;> simp [h']
    · simp only [Finset.mem_union, Finset.mem_filter]
      rcases hsupp j q hqj with h' | h'
      · exact Or.inl ⟨hj, h'.symm⟩
      · exact Or.inr ⟨hj, h'.symm⟩
  calc T.card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ ({f1 i, f2 i} : Finset Q), (T.filter (fun j => f1 j = q) ∪
        T.filter (fun j => f2 j = q)).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ ({f1 i, f2 i} : Finset Q), (M + M) := by
        apply Finset.sum_le_sum; intro q _
        refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add ?_ ?_)
        · exact hf1 q _ ((Finset.filter_subset _ _).trans hTS) (fun j hj => (Finset.mem_filter.mp hj).2)
        · exact hf2 q _ ((Finset.filter_subset _ _).trans hTS) (fun j hj => (Finset.mem_filter.mp hj).2)
    _ = ({f1 i, f2 i} : Finset Q).card * (M + M) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * (M + M) := Nat.mul_le_mul_right _ Finset.card_le_two
    _ = 4 * M := by ring

lemma fiber_inj {N : ℕ} {X : Type} [Fintype X] (a k μ : Fin 2) (P : X → Pos n)
    (hP : Function.Injective P) (b : Fin N) (q : Fin N × (tc (n + 2)).Qubit) :
    (Finset.univ.filter (fun i : X => (pe a k μ (P i)).isSome ∧
      (b, qo (pe a k μ (P i))) = q)).card ≤ 32 := by
  set Xq := Finset.univ.filter (fun x : Fin 2 × Pos n => qb x.1 x.2 = q.2) with hXq
  have hX : Xq.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx x' hx'
    simp only [hXq, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    have := qb_inj (hx.trans hx'.symm)
    exact Prod.ext this.1 this.2
  have himg : (Finset.univ.filter (fun i : X => (pe a k μ (P i)).isSome ∧
      (b, qo (pe a k μ (P i))) = q)).image P ⊆
      Xq.biUnion (fun x => Finset.univ.filter (fun r => pe a k μ r = some x)) := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨hs, hq⟩ := hi
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
    rw [Finset.mem_biUnion]
    refine ⟨x, ?_, ?_⟩
    · simp only [hXq, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hx] at hq
      exact (congrArg Prod.snd hq)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hx
  calc _ = ((Finset.univ.filter (fun i : X => (pe a k μ (P i)).isSome ∧
      (b, qo (pe a k μ (P i))) = q)).image P).card := (Finset.card_image_of_injective _ hP).symm
    _ ≤ _ := Finset.card_le_card himg
    _ ≤ ∑ x ∈ Xq, (Finset.univ.filter (fun r => pe a k μ r = some x)).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ Xq, 32 := Finset.sum_le_sum (fun x _ => pe_fiber a k μ x)
    _ = Xq.card * 32 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 1 * 32 := Nat.mul_le_mul_right _ hX
    _ = 32 := by norm_num

lemma optv_eq {N : ℕ} (b : Fin N) (y : Cfg (Fin N × (tc (n + 2)).Qubit)) (o : Option (Fin 2 × Pos n)) :
    optv b y o = if o.isSome then y (b, qo o) else 0 := by
  cases o <;> simp [optv, qo]

lemma fiber_inj' {N : ℕ} {X : Type} (a k μ : Fin 2) (P : X → Pos n)
    (hP : Function.Injective P) (b : Fin N) (q : Fin N × (tc (n + 2)).Qubit) (T : Finset X)
    (hT : ∀ i ∈ T, (pe a k μ (P i)).isSome ∧ (b, qo (pe a k μ (P i))) = q) : T.card ≤ 32 := by
  classical
  set Xq := Finset.univ.filter (fun x : Fin 2 × Pos n => qb x.1 x.2 = q.2) with hXq
  have hX : Xq.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx x' hx'
    simp only [hXq, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    have := qb_inj (hx.trans hx'.symm)
    exact Prod.ext this.1 this.2
  have himg : T.image P ⊆ Xq.biUnion (fun x => Finset.univ.filter (fun r => pe a k μ r = some x)) := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hs, hq⟩ := hT i hi
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
    rw [Finset.mem_biUnion]
    refine ⟨x, ?_, ?_⟩
    · simp only [hXq, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hx] at hq
      exact (congrArg Prod.snd hq)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hx
  calc T.card = (T.image P).card := (Finset.card_image_of_injective _ hP).symm
    _ ≤ _ := Finset.card_le_card himg
    _ ≤ ∑ x ∈ Xq, (Finset.univ.filter (fun r => pe a k μ r = some x)).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ Xq, 32 := Finset.sum_le_sum (fun x _ => by convert pe_fiber a k μ x)
    _ = Xq.card * 32 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 1 * 32 := Nat.mul_le_mul_right _ hX
    _ = 32 := by norm_num

section Sgate

variable {N : ℕ}

lemma single_circ (G : Gate (Fin N × (tc (n + 2)).Qubit) → Prop) (b : Fin N) (a k μ : Fin 2)
    {X : Type} [Fintype X] (P : X → Pos n) (hP : Function.Injective P) (c : ZMod 4)
    (hG : ∀ x, G ⟨{x}, dZ (fun y => c * lift (y x))⟩) :
    HasDepthAtMost G 129 (dZ (fun y => ∑ i, c * lift (optv b y (pe a k μ (P i))))) := by
  let S := Finset.univ.filter (fun i : X => (pe a k μ (P i)).isSome)
  let f : X → Fin N × (tc (n + 2)).Qubit := fun i => (b, qo (pe a k μ (P i)))
  have hfib : ∀ q (T : Finset X), T ⊆ S → (∀ j ∈ T, f j = q) → T.card ≤ 32 := by
    intro q T hT hTq
    apply fiber_inj' a k μ P hP b q
    intro i hi
    have := hT hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact ⟨this, hTq i hi⟩
  have h := hasDepth_dZ G (fun i => {f i}) (fun i y => c * lift (y (f i))) 128 S
    (fun i _ => hG (f i))
    (fun i _ => conflict_pair S (fun i => {f i}) f f
      (fun i x hx => Or.inl (Finset.mem_singleton.mp hx)) 32 hfib hfib i)
  have hfun : (fun y => ∑ i, c * lift (optv b y (pe a k μ (P i)))) =
      (fun y => ∑ i ∈ S, c * lift (y (f i))) := by
    funext y
    simp only [S]
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro i _
    rw [optv_eq]; split_ifs <;> simp [lift_zero, f]
  rw [hfun]; exact h

lemma pair_circ (G : Gate (Fin N × (tc (n + 2)).Qubit) → Prop) (b : Fin N) (a k μ : Fin 2)
    {X : Type} [Fintype X] (S0 : Finset X) (P1 P2 : X → Pos n)
    (hP1 : Function.Injective P1) (hP2 : Function.Injective P2)
    (hGs : ∀ x, G ⟨{x}, dZ (fun y => lift (y x))⟩)
    (hGcz : ∀ x x', x ≠ x' → G ⟨{x, x'}, dZ (fun y => dbl (y x * y x'))⟩) :
    HasDepthAtMost G (129 + 129) (dZ (fun y => ∑ i ∈ S0,
      dbl (optv b y (pe a k μ (P1 i)) * optv b y (pe a k μ (P2 i))))) := by
  let S := S0.filter (fun i => (pe a k μ (P1 i)).isSome ∧ (pe a k μ (P2 i)).isSome)
  let f1 : X → Fin N × (tc (n + 2)).Qubit := fun i => (b, qo (pe a k μ (P1 i)))
  let f2 : X → Fin N × (tc (n + 2)).Qubit := fun i => (b, qo (pe a k μ (P2 i)))
  let supp3 : X → Finset (Fin N × (tc (n + 2)).Qubit) := fun i =>
    if f1 i = f2 i then {f1 i} else {f1 i, f2 i}
  let ph3 : X → Cfg (Fin N × (tc (n + 2)).Qubit) → ZMod 4 := fun i y =>
    if f1 i = f2 i then lift (y (f1 i)) else dbl (y (f1 i) * y (f2 i))
  let S4 := S.filter (fun i => f1 i = f2 i)
  have hf1 : ∀ q (T : Finset X), T ⊆ S → (∀ j ∈ T, f1 j = q) → T.card ≤ 32 := by
    intro q T hT hTq
    apply fiber_inj' a k μ P1 hP1 b q
    intro j hj
    have := hT hj
    simp only [S, Finset.mem_filter] at this
    exact ⟨this.2.1, hTq j hj⟩
  have hf2 : ∀ q (T : Finset X), T ⊆ S → (∀ j ∈ T, f2 j = q) → T.card ≤ 32 := by
    intro q T hT hTq
    apply fiber_inj' a k μ P2 hP2 b q
    intro j hj
    have := hT hj
    simp only [S, Finset.mem_filter] at this
    exact ⟨this.2.2, hTq j hj⟩
  have h3 := hasDepth_dZ G supp3 ph3 128 S
    (fun i _ => by
      by_cases h : f1 i = f2 i
      · have e1 : supp3 i = {f1 i} := if_pos h
        have e2 : ph3 i = fun y => lift (y (f1 i)) := by funext y; exact if_pos h
        rw [e1, e2]; exact hGs _
      · have e1 : supp3 i = {f1 i, f2 i} := if_neg h
        have e2 : ph3 i = fun y => dbl (y (f1 i) * y (f2 i)) := by funext y; exact if_neg h
        rw [e1, e2]; exact hGcz _ _ h)
    (fun i _ => conflict_pair S supp3 f1 f2 (fun i x hx => by
        simp only [supp3] at hx; split_ifs at hx
        · exact Or.inl (Finset.mem_singleton.mp hx)
        · simpa using hx) 32 hf1 hf2 i)
  have h4 := hasDepth_dZ G (fun i => {f1 i}) (fun i y => lift (y (f1 i))) 128 S4
    (fun i _ => hGs _)
    (fun i _ => conflict_pair S4 (fun i => {f1 i}) f1 f1
      (fun i x hx => Or.inl (Finset.mem_singleton.mp hx)) 32
      (fun q T hT hq => hf1 q T (hT.trans (Finset.filter_subset _ _)) hq)
      (fun q T hT hq => hf1 q T (hT.trans (Finset.filter_subset _ _)) hq) i)
  have hm := hasDepth_mul G 129 129 _ _ h3 h4
  rw [dZ_mul] at hm
  suffices hfun : (fun y => ∑ i ∈ S0,
      dbl (optv b y (pe a k μ (P1 i)) * optv b y (pe a k μ (P2 i)))) =
      ((fun y => ∑ i ∈ S4, lift (y (f1 i))) + fun y => ∑ i ∈ S, ph3 i y) by
    rw [hfun]; exact hm
  funext y
  simp only [Pi.add_apply]
  have hL : ∑ i ∈ S0, dbl (optv b y (pe a k μ (P1 i)) * optv b y (pe a k μ (P2 i))) =
      ∑ i ∈ S, dbl (y (f1 i) * y (f2 i)) := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro i _
    rw [optv_eq, optv_eq]
    by_cases h1 : (pe a k μ (P1 i)).isSome <;> by_cases h2 : (pe a k μ (P2 i)).isSome <;>
      simp [h1, h2, dbl_zero, f1, f2]
  rw [hL, ← Finset.sum_filter_add_sum_filter_not S (fun i => f1 i = f2 i)]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i => f1 i = f2 i) (f := fun i => ph3 i y)]
  have e3 : ∑ i ∈ S.filter (fun i => f1 i = f2 i), ph3 i y =
      ∑ i ∈ S.filter (fun i => f1 i = f2 i), lift (y (f1 i)) := by
    apply Finset.sum_congr rfl; intro i hi
    exact if_pos (Finset.mem_filter.mp hi).2
  have e4 : ∑ i ∈ S.filter (fun i => ¬ f1 i = f2 i), ph3 i y =
      ∑ i ∈ S.filter (fun i => ¬ f1 i = f2 i), dbl (y (f1 i) * y (f2 i)) := by
    apply Finset.sum_congr rfl; intro i hi
    exact if_neg (Finset.mem_filter.mp hi).2
  have e5 : ∑ i ∈ S.filter (fun i => f1 i = f2 i), dbl (y (f1 i) * y (f2 i)) =
      ∑ i ∈ S.filter (fun i => f1 i = f2 i), (lift (y (f1 i)) + lift (y (f1 i))) := by
    apply Finset.sum_congr rfl; intro i hi
    rw [← (Finset.mem_filter.mp hi).2, zmod2_mul_self]
    unfold dbl; ring
  rw [e3, e4, e5, Finset.sum_add_distrib]
  ring

end Sgate

lemma diagP_inj : Function.Injective (diagP : Fin (n + 2) → Pos n) := by
  intro t t' h; have := congrFun h 0; simpa [diagP] using this

lemma swp_inj : Function.Injective (swp : Pos n → Pos n) := by
  intro p p' h; rw [← swp_swp p, h, swp_swp]

lemma add_e0_inj {X : Type} (P : X → Pos n) (hP : Function.Injective P) :
    Function.Injective (fun x => P x + e 0) := by
  intro x x' h; exact hP (add_right_cancel h)

theorem main_s (n N : ℕ) (q : Fin N × Fin 2) :
    ∃ U : Op (Fin N × (tc (n + 2)).Qubit),
      HasDepthAtMost (fun g => IsCZGate g ∨ IsSGate g ∨ IsSdagGate g) 774 U ∧
      Implements (blockLogState (tc (n + 2)) (tcXrep (n + 2)) N) U (sOp q) := by
  let G : Gate (Fin N × (tc (n + 2)).Qubit) → Prop := fun g => IsCZGate g ∨ IsSGate g ∨ IsSdagGate g
  let b := q.1
  let a := q.2
  have hGs : ∀ x, G ⟨{x}, dZ (fun y => lift (y x))⟩ := by
    intro x; right; left; exact ⟨x, by rw [sOp_eq_dZ]⟩
  have hGs1 : ∀ x, G ⟨{x}, dZ (fun y => 1 * lift (y x))⟩ := by
    intro x; simp only [one_mul]; exact hGs x
  have hGd : ∀ x, G ⟨{x}, dZ (fun y => 3 * lift (y x))⟩ := by
    intro x; right; right; exact ⟨x, by rw [sdagOp_eq_dZ]⟩
  have hGcz : ∀ x x', x ≠ x' → G ⟨{x, x'}, dZ (fun y => dbl (y x * y x'))⟩ := by
    intro x x' hne; left; refine ⟨x, x', hne, ?_⟩
    rw [czOp_eq_dZ]
    congr 1
    ext z; simp
  have c1 := single_circ G b a 0 0 diagP diagP_inj 1 hGs1
  have c2 := single_circ G b a 0 1 (fun t => diagP t + e 0) (add_e0_inj _ diagP_inj) 3 hGd
  have c3 := pair_circ G b a 0 0 ltPairs id swp Function.injective_id swp_inj hGs hGcz
  have c4 := pair_circ G b a 0 1 ltPairs (fun p => p + e 0) (fun p => swp p + e 0)
    (add_e0_inj _ Function.injective_id) (add_e0_inj _ swp_inj) hGs hGcz
  have h12 := hasDepth_mul G _ _ _ _ c1 c2
  have h123 := hasDepth_mul G _ _ _ _ h12 c3
  have h1234 := hasDepth_mul G _ _ _ _ h123 c4
  simp only [dZ_mul] at h1234
  refine ⟨_, h1234, ?_⟩
  rw [sOp_eq_dZ]
  apply implements_dZ
  intro s y hy
  obtain ⟨W, hW⟩ := support_rep s y hy b
  have hQ := lattice_S (n := n) a (fun α => s (b, α)) W
  rw [← hW] at hQ
  rw [show s q = s (b, a) from rfl, ← hQ]
  simp only [Pi.add_apply, id]
  unfold Qz
  simp only [pull_Ly, one_mul, Finset.sum_add_distrib]
  ring

/-! ## Classification of cocycles: holonomies and integration -/

def hol0 (Z : Coch n) : ZMod 2 := ∑ i : Fin (n + 2), Z 0 ![i, 0]
def hol1 (Z : Coch n) : ZMod 2 := ∑ j : Fin (n + 2), Z 1 ![0, j]

def finOf (i : ℕ) : Fin (n + 2) := ⟨i % (n + 2), Nat.mod_lt _ (by omega)⟩

lemma finOf_val (i : Fin (n + 2)) : finOf i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

lemma finOf_succ (i : ℕ) : (finOf (i + 1) : Fin (n + 2)) = finOf i + 1 := by
  apply Fin.ext
  simp only [finOf, Fin.val_add]
  have : (1 : Fin (n + 2)).val = 1 % (n + 2) := rfl
  rw [this, Nat.add_mod]

lemma h2z : (2 : ZMod 2) = 0 := rfl

lemma eq_of_add_zero' (a b : ZMod 2) (h : a + b = 0) : a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp_all

lemma vec_add_e0 (x j : Fin (n + 2)) : (![x, j] : Pos n) + e 0 = ![x + 1, j] := by
  funext i; fin_cases i <;> simp [e_apply]

lemma vec_add_e1 (x j : Fin (n + 2)) : (![x, j] : Pos n) + e 1 = ![x, j + 1] := by
  funext i; fin_cases i <;> simp [e_apply]

lemma vec_eta (p : Pos n) : (![p 0, p 1] : Pos n) = p := by
  funext i; fin_cases i <;> rfl

lemma tele (g : ℕ → ZMod 2) (m : ℕ) : ∑ j ∈ Finset.range m, (g j + g (j + 1)) = g 0 + g m := by
  induction m with
  | zero => simp; exact (zmod2_add_self _).symm
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    linear_combination (g m) * h2z

lemma colhol_const (Z : Coch n) (hZ : IsCoc Z) (x : Fin (n + 2)) :
    ∑ j : Fin (n + 2), Z 1 ![x + 1, j] = ∑ j : Fin (n + 2), Z 1 ![x, j] := by
  have h : ∀ j : Fin (n + 2), Z 1 ![x + 1, j] = Z 1 ![x, j] + Z 0 ![x, j] + Z 0 ![x, j + 1] := by
    intro j
    have := hZ 0 1 ![x, j]
    rw [vec_add_e0, vec_add_e1] at this
    apply eq_of_add_zero'
    linear_combination this
  simp only [h, Finset.sum_add_distrib]
  have hs : ∑ j : Fin (n + 2), Z 0 ![x, j + 1] = ∑ j : Fin (n + 2), Z 0 ![x, j] :=
    Equiv.sum_comp (Equiv.addRight 1) (fun j => Z 0 ![x, j])
  rw [hs, add_assoc, zmod2_add_self, add_zero]

lemma colhol_zero (Z : Coch n) (hZ : IsCoc Z) (h1 : hol1 Z = 0) (x : Fin (n + 2)) :
    ∑ j : Fin (n + 2), Z 1 ![x, j] = 0 := by
  rw [← finOf_val x]
  induction x.val with
  | zero => exact h1
  | succ k ih => rw [finOf_succ, colhol_const Z hZ, ih]

lemma integrate (Z : Coch n) (hZ : IsCoc Z) (h0 : hol0 Z = 0) (h1 : hol1 Z = 0) :
    ∃ W : Pos n → ZMod 2, cobd W = Z := by
  let W : Pos n → ZMod 2 := fun p =>
    (∑ i ∈ Finset.range (p 0).val, Z 0 ![finOf i, 0]) +
      ∑ j ∈ Finset.range (p 1).val, Z 1 ![p 0, finOf j]
  refine ⟨W, ?_⟩
  have hcol : ∀ x : Fin (n + 2), ∑ j ∈ Finset.range (n + 2), Z 1 ![x, finOf j] = 0 := by
    intro x
    rw [← colhol_zero Z hZ h1 x, ← Fin.sum_univ_eq_sum_range (fun j => Z 1 ![x, finOf j])]
    simp only [finOf_val]
  have hrow : ∑ i ∈ Finset.range (n + 2), Z 0 ![finOf i, 0] = 0 := by
    rw [← h0, ← Fin.sum_univ_eq_sum_range (fun i => Z 0 ![finOf i, 0])]
    simp only [finOf_val]; rfl
  funext μ p
  rw [← vec_eta p]
  set x := p 0
  set j := p 1
  rcases fin2_cases μ with rfl | rfl
  · -- direction 0
    simp only [cobd, vec_add_e0, W]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcoc : ∀ m : ℕ, Z 1 ![x + 1, finOf m] + Z 1 ![x, finOf m] =
        Z 0 ![x, finOf m] + Z 0 ![x, finOf (m + 1)] := by
      intro m
      have := hZ 0 1 ![x, finOf m]
      rw [vec_add_e0, vec_add_e1, ← finOf_succ] at this
      apply eq_of_add_zero'
      linear_combination this
    have ht : ∑ m ∈ Finset.range j.val, (Z 1 ![x + 1, finOf m] + Z 1 ![x, finOf m]) =
        Z 0 ![x, finOf 0] + Z 0 ![x, finOf j.val] := by
      rw [Finset.sum_congr rfl (fun m _ => hcoc m)]
      exact tele (fun m => Z 0 ![x, finOf m]) j.val
    rw [finOf_val] at ht
    have hf0 : (finOf 0 : Fin (n + 2)) = 0 := rfl
    rw [hf0] at ht
    by_cases hx : x.val = n + 1
    · have hx1 : (x + 1).val = 0 := by rw [val_add_one', if_pos hx]
      rw [hx1, Finset.range_zero, Finset.sum_empty, zero_add]
      have hr : ∑ i ∈ Finset.range x.val, Z 0 ![finOf i, 0] = Z 0 ![x, 0] := by
        have : ∑ i ∈ Finset.range (x.val + 1), Z 0 ![finOf i, 0] = 0 := by
          rw [show x.val + 1 = n + 2 by omega]; exact hrow
        rw [Finset.sum_range_succ, finOf_val] at this
        exact eq_of_add_zero' _ _ this
      rw [hr]
      have : ∑ m ∈ Finset.range j.val, Z 1 ![x + 1, finOf m] =
          ∑ m ∈ Finset.range j.val, Z 1 ![x, finOf m] + (Z 0 ![x, 0] + Z 0 ![x, j]) := by
        rw [← ht, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro m _
        linear_combination (-Z 1 ![x, finOf m]) * h2z
      rw [this]
      linear_combination (Z 0 ![x, 0] + ∑ m ∈ Finset.range j.val, Z 1 ![x, finOf m]) *
        h2z
    · have hx1 : (x + 1).val = x.val + 1 := by rw [val_add_one', if_neg hx]
      rw [hx1, Finset.sum_range_succ, finOf_val]
      have : ∑ m ∈ Finset.range j.val, Z 1 ![x + 1, finOf m] =
          ∑ m ∈ Finset.range j.val, Z 1 ![x, finOf m] + (Z 0 ![x, 0] + Z 0 ![x, j]) := by
        rw [← ht, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro m _
        linear_combination (-Z 1 ![x, finOf m]) * h2z
      rw [this]
      linear_combination (Z 0 ![x, 0] + ∑ m ∈ Finset.range j.val, Z 1 ![x, finOf m] +
        ∑ i ∈ Finset.range x.val, Z 0 ![finOf i, 0]) * h2z
  · -- direction 1
    simp only [cobd, vec_add_e1, W]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hj : j.val = n + 1
    · have hj1 : (j + 1).val = 0 := by rw [val_add_one', if_pos hj]
      rw [hj1, Finset.range_zero, Finset.sum_empty, add_zero]
      have : ∑ m ∈ Finset.range (j.val + 1), Z 1 ![x, finOf m] = 0 := by
        rw [show j.val + 1 = n + 2 by omega]; exact hcol x
      rw [Finset.sum_range_succ, finOf_val] at this
      linear_combination this + (∑ i ∈ Finset.range x.val, Z 0 ![finOf i, 0] - Z 1 ![x, j]) * h2z
    · have hj1 : (j + 1).val = j.val + 1 := by rw [val_add_one', if_neg hj]
      rw [hj1, Finset.sum_range_succ, finOf_val]
      linear_combination (∑ i ∈ Finset.range x.val, Z 0 ![finOf i, 0] +
        ∑ m ∈ Finset.range j.val, Z 1 ![x, finOf m]) * h2z

lemma hol0_add (A B : Coch n) : hol0 (A + B) = hol0 A + hol0 B := by
  simp [hol0, Finset.sum_add_distrib]
lemma hol1_add (A B : Coch n) : hol1 (A + B) = hol1 A + hol1 B := by
  simp [hol1, Finset.sum_add_distrib]
lemma hol0_smul (c : ZMod 2) (A : Coch n) : hol0 (c • A) = c * hol0 A := by
  simp [hol0, Finset.mul_sum]
lemma hol1_smul (c : ZMod 2) (A : Coch n) : hol1 (c • A) = c * hol1 A := by
  simp [hol1, Finset.mul_sum]

lemma hol0_X0 : hol0 (Xp 0 : Coch n) = 1 := by
  simp [hol0, Xp, pc, Finset.sum_ite_eq']
lemma hol0_X1 : hol0 (Xp 1 : Coch n) = 0 := by
  simp [hol0, Xp]
lemma hol1_X0 : hol1 (Xp 0 : Coch n) = 0 := by
  simp [hol1, Xp]
lemma hol1_X1 : hol1 (Xp 1 : Coch n) = 1 := by
  simp [hol1, Xp, pc, Finset.sum_ite_eq']

lemma hol0_cobd (w : Pos n → ZMod 2) : hol0 (cobd w) = 0 := by
  unfold hol0 cobd
  simp only [vec_add_e0, Finset.sum_add_distrib]
  rw [show ∑ i : Fin (n + 2), w ![i + 1, 0] = ∑ i : Fin (n + 2), w ![i, 0] from
    Equiv.sum_comp (Equiv.addRight 1) (fun i => w ![i, 0])]
  exact zmod2_add_self _

lemma hol1_cobd (w : Pos n → ZMod 2) : hol1 (cobd w) = 0 := by
  unfold hol1 cobd
  simp only [vec_add_e1, Finset.sum_add_distrib]
  rw [show ∑ j : Fin (n + 2), w ![0, j + 1] = ∑ j : Fin (n + 2), w ![0, j] from
    Equiv.sum_comp (Equiv.addRight 1) (fun j => w ![0, j])]
  exact zmod2_add_self _

lemma isCoc_Xp (a : Fin 2) : IsCoc (Xp a : Coch n) := by
  have : (Xp a : Coch n) = Lp a (pc a) := rfl
  rw [this]; exact isCoc_Lp _ _

theorem classify (Z : Coch n) (hZ : IsCoc Z) :
    ∃ W, Z = hol0 Z • Xp 0 + hol1 Z • Xp 1 + cobd W := by
  let Z' := Z + hol0 Z • Xp 0 + hol1 Z • Xp 1
  have hZ' : IsCoc Z' := isCoc_add (isCoc_add hZ (isCoc_smul _ (isCoc_Xp 0))) (isCoc_smul _ (isCoc_Xp 1))
  have h0 : hol0 Z' = 0 := by
    simp only [Z', hol0_add, hol0_smul, hol0_X0, hol0_X1, mul_one, mul_zero, add_zero]
    exact zmod2_add_self _
  have h1 : hol1 Z' = 0 := by
    simp only [Z', hol1_add, hol1_smul, hol1_X0, hol1_X1, mul_one, mul_zero, add_zero]
    exact zmod2_add_self _
  obtain ⟨W, hW⟩ := integrate Z' hZ' h0 h1
  refine ⟨W, ?_⟩
  rw [hW]
  funext μ p
  simp only [Z', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-(hol0 Z * Xp 0 μ p + hol1 Z * Xp 1 μ p)) * h2z

/-- The lattice form of the coset condition of a logical basis state. -/
def InCoset {N : ℕ} (s : Cfg (Fin N × Fin 2)) (y : Cfg (Fin N × (tc (n + 2)).Qubit)) : Prop :=
  ∀ b, ∃ W : Pos n → ZMod 2, Ly y b = ∑ α, s (b, α) • Xp α + cobd W

/-- extension of a vertex function to the `X`-check basis elements -/
def Wext (W : Pos n → ZMod 2) : (tc (n + 2)).ι → ZMod 2 := fun x =>
  match x with
  | (Sum.inr i, Sum.inl j) => W ![i, j]
  | _ => 0

lemma Wext_Wv (W : Pos n → ZMod 2) (p : Pos n) : Wext W (Wv p) = W p := by
  simp only [Wext, Wv]; rw [vec_eta]

lemma cobd_Wext_off (W : Pos n → ZMod 2) (x : (tc (n + 2)).ι) (hx : (tc (n + 2)).deg x ≠ 0) :
    (tc (n + 2)).cobdMap (Wext W) x = 0 := by
  simp only [BasedComplex.cobdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  apply Finset.sum_eq_zero
  rintro ⟨y1, y2⟩ _
  rcases y1 with v | v <;> rcases y2 with u | u <;> simp only [Wext, mul_zero]
  rcases x with ⟨x1 | x1, x2 | x2⟩
  · exfalso; apply hx; simp [tc, tensor, ising, BasedComplex.dual]
  · simp [tc, tensor, ising, BasedComplex.dual, Matrix.transpose]
  · simp [tc, tensor, ising, BasedComplex.dual, Matrix.transpose]
  · exfalso; apply hx; simp [tc, tensor, ising, BasedComplex.dual]

lemma xrep_off (α : Fin 2) (x : (tc (n + 2)).ι) (hx : (tc (n + 2)).deg x ≠ 0) :
    tcXrep (n + 2) α x = 0 := by
  rcases x with ⟨x1 | x1, x2 | x2⟩
  · exfalso; apply hx; simp [tc, tensor, ising, BasedComplex.dual]
  · rcases fin2_cases α with rfl | rfl <;> simp [tcXrep, ind, isEdge, isEdge0, isVert, isVert0]
  · rcases fin2_cases α with rfl | rfl <;> simp [tcXrep, ind, isEdge, isEdge0, isVert, isVert0]
  · exfalso; apply hx; simp [tc, tensor, ising, BasedComplex.dual]

lemma bls_of_coset {N : ℕ} (s : Cfg (Fin N × Fin 2)) (y : Cfg (Fin N × (tc (n + 2)).Qubit))
    (h : InCoset s y) : blockLogState (tc (n + 2)) (tcXrep (n + 2)) N s y = 1 := by
  unfold blockLogState
  apply Finset.prod_eq_one
  intro b _
  obtain ⟨W, hW⟩ := h b
  rw [if_pos]
  refine ⟨?_, ⟨Wext W, ?_⟩⟩
  · intro x hx
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (tc (n + 2)).ofQ (fun q => y (b, q)) x = 0 by
      unfold BasedComplex.ofQ; rw [dif_neg hx]]
    simp [xrep_off _ x hx]
  · funext x
    by_cases hx : (tc (n + 2)).deg x = 0
    · obtain ⟨μ, p, hq⟩ := qb_surj ⟨x, hx⟩
      have hxv : x = qbv μ p := congrArg Subtype.val hq
      subst hxv
      rw [cobd_qbv, Wext_Wv, Wext_Wv]
      have h1 := congrFun (congrFun hW μ) p
      simp only [Ly, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cobd] at h1
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofQ_qbv, xrep_qbv]
      rw [h1]; ring
    · rw [cobd_Wext_off W x hx]
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [show (tc (n + 2)).ofQ (fun q => y (b, q)) x = 0 by
        unfold BasedComplex.ofQ; rw [dif_neg hx]]
      simp [xrep_off _ x hx]

lemma bls_eq {N : ℕ} (s : Cfg (Fin N × Fin 2)) (y : Cfg (Fin N × (tc (n + 2)).Qubit)) :
    blockLogState (tc (n + 2)) (tcXrep (n + 2)) N s y = if InCoset s y then 1 else 0 := by
  split_ifs with h
  · exact bls_of_coset s y h
  · by_contra hne
    exact h (fun b => support_rep s y hne b)

/-! ## `CNOT` circuits -/

section Perm

variable {Q : Type} [Fintype Q]

def permOp (f : Cfg Q → Cfg Q) : Op Q := Matrix.of fun s t => if s = f t then 1 else 0

lemma permOp_mul (f g : Cfg Q → Cfg Q) : permOp f * permOp g = permOp (f ∘ g) := by
  ext s t
  simp only [permOp, Matrix.mul_apply, Matrix.of_apply, Function.comp_apply, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single (g t)]
  · simp
  · intro b _ hb; rw [if_neg hb]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permOp_id : permOp (id : Cfg Q → Cfg Q) = 1 := by
  ext s t; simp [permOp, Matrix.one_apply]

lemma cnotOp_eq (c t : Q) : cnotOp c t = permOp (fun s => s + Pi.single t (s c)) := rfl

def AT {ι : Type} (ctl tgt : ι → Q) (T : Finset ι) (y : Cfg Q) : Cfg Q :=
  y + ∑ i ∈ T, Pi.single (tgt i) (y (ctl i))

lemma AT_ctl {ι : Type} (ctl tgt : ι → Q) (T : Finset ι) (y : Cfg Q) (x : Q)
    (hx : ∀ j ∈ T, x ≠ tgt j) : AT ctl tgt T y x = y x := by
  simp only [AT, Pi.add_apply, Finset.sum_apply]
  rw [Finset.sum_eq_zero]; · simp
  intro j hj; rw [Pi.single_apply, if_neg (hx j hj)]

lemma AT_comp {ι : Type} (ctl tgt : ι → Q) (T T' : Finset ι) (hd : Disjoint T T')
    (hc : ∀ i ∈ T, ∀ j ∈ T', ctl i ≠ tgt j) :
    AT ctl tgt T ∘ AT ctl tgt T' = AT ctl tgt (T ∪ T') := by
  funext y
  show AT ctl tgt T (AT ctl tgt T' y) = AT ctl tgt (T ∪ T') y
  have hx : ∀ i ∈ T, AT ctl tgt T' y (ctl i) = y (ctl i) :=
    fun i hi => AT_ctl ctl tgt T' y (ctl i) (fun j hj => hc i hi j hj)
  calc AT ctl tgt T (AT ctl tgt T' y) =
        AT ctl tgt T' y + ∑ i ∈ T, Pi.single (tgt i) (AT ctl tgt T' y (ctl i)) := rfl
    _ = AT ctl tgt T' y + ∑ i ∈ T, Pi.single (tgt i) (y (ctl i)) := by
        rw [Finset.sum_congr rfl (fun i hi => by rw [hx i hi])]
    _ = AT ctl tgt (T ∪ T') y := by
        unfold AT; rw [Finset.sum_union hd]; abel

lemma AT_empty {ι : Type} (ctl tgt : ι → Q) : AT ctl tgt (∅ : Finset ι) = id := by
  funext y; simp [AT]

lemma AT_single {ι : Type} (ctl tgt : ι → Q) (i : ι) :
    AT ctl tgt {i} = fun y => y + Pi.single (tgt i) (y (ctl i)) := by
  funext y; simp [AT]

/-- a list of `CNOT`s whose controls are never targets is the additive map -/
lemma list_cnot {ι : Type} (ctl tgt : ι → Q) (S : Finset ι) (hdis : ∀ i ∈ S, ∀ j ∈ S, ctl i ≠ tgt j)
    (l : List ι) (hl : l.Nodup) (hlS : ∀ i ∈ l, i ∈ S) :
    (l.map fun i => cnotOp (ctl i) (tgt i)).prod = permOp (AT ctl tgt l.toFinset) := by
  induction l with
  | nil => simp [AT_empty, permOp_id]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih (List.nodup_cons.mp hl).2
      (fun i hi => hlS i (List.mem_cons_of_mem a hi))]
    rw [cnotOp_eq, permOp_mul, ← AT_single, AT_comp]
    · rw [List.toFinset_cons, Finset.insert_eq]
    · rw [Finset.disjoint_singleton_left]; simpa using (List.nodup_cons.mp hl).1
    · intro i hi j hj
      rw [Finset.mem_singleton] at hi; subst hi
      exact hdis _ (hlS _ (by simp)) _ (hlS _ (List.mem_cons_of_mem _ (List.mem_toFinset.mp hj)))

lemma hasDepth_cnot {ι : Type} (S : Finset ι) (ctl tgt : ι → Q)
    (hdis : ∀ i ∈ S, ∀ j ∈ S, ctl i ≠ tgt j) (M : ℕ)
    (hf1 : ∀ q (T : Finset ι), T ⊆ S → (∀ j ∈ T, ctl j = q) → T.card ≤ M)
    (hf2 : ∀ q (T : Finset ι), T ⊆ S → (∀ j ∈ T, tgt j = q) → T.card ≤ M) :
    HasDepthAtMost IsCNOTGate (4 * M + 1) (permOp (AT ctl tgt S)) := by
  have hS' := fun i (_ : i ∈ S) => conflict_pair S (fun i => ({ctl i, tgt i} : Finset Q)) ctl tgt
    (fun i x hx => by simpa using hx) M hf1 hf2 i
  set K := 4 * M
  let supp : ι → Finset Q := fun i => {ctl i, tgt i}
  have hS : ∀ i ∈ S, (S.filter (fun j => j ≠ i ∧ ¬ Disjoint (supp i) (supp j))).card ≤ K :=
    fun i hi => hS' i hi _ (Finset.filter_subset _ _) (fun j hj => (Finset.mem_filter.mp hj).2)
  obtain ⟨col, hcol⟩ := exists_coloring supp K S hS
  let gate : ι → Gate Q := fun i => ⟨{ctl i, tgt i}, cnotOp (ctl i) (tgt i)⟩
  let lst : Fin (K + 1) → List ι := fun c => (S.filter (fun i => col i = c)).toList
  let Ls : List (List (Gate Q)) := (Finset.univ : Finset (Fin (K + 1))).toList.map
    (fun c => (lst c).map gate)
  refine ⟨Ls, ?_, by simp [Ls], ?_⟩
  · intro L hL
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hL
    constructor
    · intro g hg
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      have hiS := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).1
      exact ⟨ctl i, tgt i, hdis i hiS i hiS, rfl⟩
    · rw [List.pairwise_map]
      apply List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList _)
      intro i hi j hj hij
      have hi' := Finset.mem_filter.mp (Finset.mem_toList.mp hi)
      have hj' := Finset.mem_filter.mp (Finset.mem_toList.mp hj)
      exact hcol i hi'.1 j hj'.1 hij (hi'.2.trans hj'.2.symm)
  · have hlay : ∀ c, layerOp ((lst c).map gate) = permOp (AT ctl tgt (S.filter (fun i => col i = c))) := by
      intro c
      unfold layerOp
      rw [List.map_map]
      have := list_cnot ctl tgt S hdis (lst c) (Finset.nodup_toList _)
        (fun i hi => (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).1)
      simp only [lst, Finset.toList_toFinset] at this
      exact this
    have key : ∀ cs : List (Fin (K + 1)), cs.Nodup →
        (cs.map fun c => permOp (AT ctl tgt (S.filter (fun i => col i = c)))).prod =
        permOp (AT ctl tgt (S.filter (fun i => col i ∈ cs))) := by
      intro cs hcs
      induction cs with
      | nil => simp [AT_empty, permOp_id]
      | cons c cs ih =>
        rw [List.map_cons, List.prod_cons, ih (List.nodup_cons.mp hcs).2, permOp_mul, AT_comp]
        · congr 2; ext i; simp [Finset.mem_filter, List.mem_cons]; tauto
        · rw [Finset.disjoint_left]
          intro i hi hi'
          simp only [Finset.mem_filter] at hi hi'
          exact (List.nodup_cons.mp hcs).1 (hi.2 ▸ hi'.2)
        · intro i hi j hj
          exact hdis i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
    unfold circuitOp
    rw [show Ls.map layerOp = (Finset.univ : Finset (Fin (K + 1))).toList.map
        (fun c => permOp (AT ctl tgt (S.filter (fun i => col i = c)))) by
      simp only [Ls, List.map_map]; exact List.map_congr_left (fun c _ => hlay c)]
    rw [← List.map_reverse, key _ (List.nodup_reverse.mpr (Finset.nodup_toList _))]
    congr 2
    ext i; simp

lemma implements_perm {L : Type} [Fintype L] (st : Cfg L → State Q) (f : Cfg Q → Cfg Q)
    (F : Cfg L → Cfg L) (hf : ∀ y, f (f y) = y) (hst : ∀ s y, st s (f y) = st (F s) y) :
    Implements st (permOp f) (permOp F) := by
  intro s
  funext z
  simp only [permOp, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (f z), Finset.sum_eq_single (F s)]
  · simp [hf, hst]
  · intro b _ hb; rw [if_neg hb]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb; rw [if_neg]; intro h; apply hb; rw [h, hf]
  · intro h; exact absurd (Finset.mem_univ _) h

end Perm

/-! ## The logical `CNOT`: folded cup product followed by the `ZX`-duality -/

def dq (x : Fin 2 × Pos n) : Coch n := fun μ p => if (μ, p) = x then 1 else 0

def zopt (Z : Coch n) (o : Option (Fin 2 × Pos n)) : ZMod 2 :=
  match o with
  | none => 0
  | some x => Z x.1 x.2

lemma pull_eq_zopt (a k : Fin 2) (Z : Coch n) (μ : Fin 2) (r : Pos n) :
    pull a k Z μ r = zopt Z (pe a k μ r) := rfl

lemma zopt_add (Z Z' : Coch n) (o : Option (Fin 2 × Pos n)) :
    zopt (Z + Z') o = zopt Z o + zopt Z' o := by cases o <;> simp [zopt]

lemma zopt_sum {ι : Type} (s : Finset ι) (Z : ι → Coch n) (o : Option (Fin 2 × Pos n)) :
    zopt (∑ i ∈ s, Z i) o = ∑ i ∈ s, zopt (Z i) o := by
  cases o <;> simp [zopt, Finset.sum_apply]

section CN

variable {N : ℕ} (ax : Fin 2 → Fin 2) (b : Fin N)

lemma bil_term (y : Cfg (Fin N × (tc (n + 2)).Qubit)) (o1 o2 : Option (Fin 2 × Pos n)) (Z : Coch n) :
    (if o1.isSome ∧ o2.isSome then y (b, qo o1) * zopt Z o2 else 0) = optv b y o1 * zopt Z o2 := by
  cases o1 <;> cases o2 <;> simp [zopt, qo, optv]

def Bil (y : Cfg (Fin N × (tc (n + 2)).Qubit)) (Z : Coch n) : ZMod 2 :=
  ∑ i ∈ GS (n := n) ax, y (b, qo (pk0 ax i)) * zopt Z (pk1 ax i)

lemma phys_bil (y : Cfg (Fin N × (tc (n + 2)).Qubit)) (Z : Coch n) :
    Bil ax b y Z = cup (pull (ax 0) 0 (Ly y b)) (pull (ax 1) 1 Z) := by
  unfold cup Bil
  rw [← Fintype.sum_prod_type' (f := fun r j => pull (ax 0) 0 (Ly y b) (sg j 0) r *
      pull (ax 1) 1 Z (sg j 1) (r + e (sg j 0)))]
  unfold GS
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  rintro ⟨r, j⟩ _
  simp only [pull_Ly, pull_eq_zopt, pk0, pk1]
  exact bil_term b y _ _ Z

lemma Bil_add (y : Cfg (Fin N × (tc (n + 2)).Qubit)) (Z Z' : Coch n) :
    Bil ax b y (Z + Z') = Bil ax b y Z + Bil ax b y Z' := by
  simp only [Bil, zopt_add, mul_add, Finset.sum_add_distrib]

lemma Bil_sum (y : Cfg (Fin N × (tc (n + 2)).Qubit)) {ι : Type} (s : Finset ι) (Z : ι → Coch n) :
    Bil ax b y (∑ i ∈ s, Z i) = ∑ i ∈ s, Bil ax b y (Z i) := by
  simp only [Bil, zopt_sum, Finset.mul_sum]
  exact Finset.sum_comm

end CN

lemma one_sub_fin2 (ν : Fin 2) : 1 - (1 - ν) = ν := by fin_cases ν <;> rfl

lemma sum_dq_row (c : Pos n) : ∑ i : Fin (n + 2), dq (1, c - ![i, 0]) = (Lp 1 (c 1) : Coch n) := by
  funext μ r
  simp only [Finset.sum_apply, dq, Lp]
  by_cases hμ : μ = 1
  · subst hμ
    by_cases hr : r 1 = c 1
    · simp only [hr, and_self, if_true]
      rw [Finset.sum_eq_single (c 0 - r 0)]
      · rw [if_pos]; congr 1; funext k; fin_cases k <;> simp [hr]
      · intro i _ hi; rw [if_neg]; intro h
        apply hi; have := congrFun (congrArg Prod.snd h) 0; simp at this; rw [this]; abel
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hr, and_false, if_false]
      apply Finset.sum_eq_zero; intro i _; rw [if_neg]; intro h
      apply hr; have := congrFun (congrArg Prod.snd h) 1; simpa using this
  · simp only [hμ, false_and, if_false]
    apply Finset.sum_eq_zero; intro i _; rw [if_neg]; intro h; exact hμ (congrArg Prod.fst h)

lemma sum_dq_col (c : Pos n) : ∑ j : Fin (n + 2), dq (0, c - ![0, j]) = (Lp 0 (c 0) : Coch n) := by
  funext μ r
  simp only [Finset.sum_apply, dq, Lp]
  by_cases hμ : μ = 0
  · subst hμ
    by_cases hr : r 0 = c 0
    · simp only [hr, and_self, if_true]
      rw [Finset.sum_eq_single (c 1 - r 1)]
      · rw [if_pos]; congr 1; funext k; fin_cases k <;> simp [hr]
      · intro i _ hi; rw [if_neg]; intro h
        apply hi; have := congrFun (congrArg Prod.snd h) 1; simp at this; rw [this]; abel
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hr, and_false, if_false]
      apply Finset.sum_eq_zero; intro i _; rw [if_neg]; intro h
      apply hr; have := congrFun (congrArg Prod.snd h) 0; simpa using this
  · simp only [hμ, false_and, if_false]
    apply Finset.sum_eq_zero; intro i _; rw [if_neg]; intro h; exact hμ (congrArg Prod.fst h)

lemma dq_star (q : Pos n) : dq (1, q) + dq (1, q - e 1) + dq (0, q) + dq (0, q - e 0) =
    (cobd (dlt q) : Coch n) := by
  funext μ r
  simp only [Pi.add_apply, dq, cobd, dlt, Prod.mk.injEq]
  rcases fin2_cases μ with rfl | rfl
  · have h1 : (r + e 0 = q) ↔ (r = q - e 0) := ⟨fun h => by rw [← h]; abel, fun h => by rw [h]; abel⟩
    simp only [show (0 : Fin 2) ≠ 1 by decide, false_and, if_false, zero_add, true_and, h1]
    ring
  · have h1 : (r + e 1 = q) ↔ (r = q - e 1) := ⟨fun h => by rw [← h]; abel, fun h => by rw [h]; abel⟩
    simp only [show (1 : Fin 2) ≠ 0 by decide, false_and, if_false, add_zero, true_and, h1]
    ring

lemma Lp_class (k : Fin 2) (t : Fin (n + 2)) :
    ∃ W, (Lp k t : Coch n) = ∑ α, (if α = k then (1 : ZMod 2) else 0) • Xp α + cobd W := by
  obtain ⟨W, hW⟩ := classify (Lp k t : Coch n) (isCoc_Lp k t)
  refine ⟨W, ?_⟩
  rw [hW, Fin.sum_univ_two]
  congr 1
  rcases fin2_cases k with rfl | rfl
  · have h0 : hol0 (Lp 0 t : Coch n) = 1 := by simp [hol0, Lp, Finset.sum_ite_eq']
    have h1 : hol1 (Lp 0 t : Coch n) = 0 := by simp [hol1, Lp]
    rw [h0, h1]; simp
  · have h0 : hol0 (Lp 1 t : Coch n) = 0 := by simp [hol0, Lp]
    have h1 : hol1 (Lp 1 t : Coch n) = 1 := by simp [hol1, Lp, Finset.sum_ite_eq']
    rw [h0, h1]; simp

def mOf : Fin (n + 2) := finOf (2 * ((n + 2) / 4) + 1)
def cc : Pos n := ![mOf, mOf]

def tqo (o : Option (Fin 2 × Pos n)) : (tc (n + 2)).Qubit :=
  match o with
  | some x => qb (1 - x.1) (cc - x.2)
  | none => qb 0 0

lemma cond_iff (ν : Fin 2) (r : Pos n) (x : Fin 2 × Pos n) :
    qb ν r = qb (1 - x.1) (cc - x.2) ↔ (x.1, x.2) = (1 - ν, cc - r) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := qb_inj h
    refine Prod.ext ?_ ?_
    · simp only; rw [h1, one_sub_fin2]
    · simp only; rw [h2]; abel
  · intro h
    have h1 : x.1 = 1 - ν := congrArg Prod.fst h
    have h2 : x.2 = cc - r := congrArg Prod.snd h
    rw [h1, h2, one_sub_fin2, show cc - (cc - r) = r by abel]

section CNOTsec

variable {N : ℕ} (ax : Fin 2 → Fin 2) (b b' : Fin N)

def ctlF (i : Pos n × Fin 2) : Fin N × (tc (n + 2)).Qubit := (b, qo (pk0 ax i))
def tgtF (i : Pos n × Fin 2) : Fin N × (tc (n + 2)).Qubit := (b', tqo (pk1 ax i))

lemma AT_lat (y : Cfg (Fin N × (tc (n + 2)).Qubit)) (ν : Fin 2) (r : Pos n) :
    AT (ctlF ax b) (tgtF ax b') (GS ax) y (b', qb ν r) =
      y (b', qb ν r) + Bil ax b y (dq (1 - ν, cc - r)) := by
  unfold AT
  simp only [Pi.add_apply, Finset.sum_apply]
  congr 1
  unfold Bil
  apply Finset.sum_congr rfl
  intro i hi
  have hs : (pk1 ax i).isSome := (Finset.mem_filter.mp hi).2.2
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
  by_cases hc : qb ν r = qb (1 - x.1) (cc - x.2)
  · have hz : ((b', qb ν r) : Fin N × (tc (n + 2)).Qubit) = tgtF ax b' i := by
      simp only [tgtF, hx, tqo, hc]
    rw [hz]
    refine Eq.trans (?_ : _ = y (ctlF ax b i)) ?_
    · simp [Pi.single, Function.update]
    have := (cond_iff ν r x).mp hc
    simp only [ctlF, hx, zopt, dq]
    rw [if_pos this, mul_one]
  · have hz : ((b', qb ν r) : Fin N × (tc (n + 2)).Qubit) ≠ tgtF ax b' i := by
      simp only [tgtF, hx, tqo]; intro h; exact hc (congrArg Prod.snd h)
    refine Eq.trans (?_ : _ = (0 : ZMod 2)) ?_
    · simp only [Pi.single, Function.update]; rw [dif_neg hz]; rfl
    have : ¬ ((x.1, x.2) = (1 - ν, cc - r)) := fun h' => hc ((cond_iff ν r x).mpr h')
    simp only [ctlF, hx, zopt, dq]
    rw [if_neg this, mul_zero]

lemma AT_other (y : Cfg (Fin N × (tc (n + 2)).Qubit)) (b'' : Fin N) (hb : b'' ≠ b')
    (q : (tc (n + 2)).Qubit) :
    AT (ctlF ax b) (tgtF ax b') (GS ax) y (b'', q) = y (b'', q) := by
  apply AT_ctl
  intro j _ h
  exact hb (congrArg Prod.fst h)

lemma Bil_cobd (y : Cfg (Fin N × (tc (n + 2)).Qubit)) (hY : IsCoc (pull (ax 0) 0 (Ly y b)))
    (w : Pos n → ZMod 2) : Bil ax b y (cobd w) = 0 := by
  rw [phys_bil, pull_cobd, cup_cobd2 _ _ hY]

lemma Phi_coc (y : Cfg (Fin N × (tc (n + 2)).Qubit)) (hY : IsCoc (pull (ax 0) 0 (Ly y b))) :
    IsCoc (fun ν r => Bil ax b y (dq (1 - ν, cc - r)) : Coch n) := by
  intro μ ν p
  have key : Bil ax b y (dq (1, cc - p)) + Bil ax b y (dq (1, cc - p - e 1)) +
      Bil ax b y (dq (0, cc - p)) + Bil ax b y (dq (0, cc - p - e 0)) = 0 := by
    rw [← Bil_add, ← Bil_add, ← Bil_add, dq_star, Bil_cobd ax b y hY]
  have s1 : cc - (p + e 1) = cc - p - e 1 := by abel
  have s0 : cc - (p + e 0) = cc - p - e 0 := by abel
  rcases fin2_cases μ with rfl | rfl <;> rcases fin2_cases ν with rfl | rfl
  · exact zmod2_four _ _
  · simp only [show (1 : Fin 2) - 0 = 1 from rfl, show (1 : Fin 2) - 1 = 0 from rfl, s0, s1]
    linear_combination key
  · simp only [show (1 : Fin 2) - 0 = 1 from rfl, show (1 : Fin 2) - 1 = 0 from rfl, s0, s1]
    linear_combination key
  · exact zmod2_four _ _

lemma Bil_Lp (s : Cfg (Fin N × Fin 2)) (y : Cfg (Fin N × (tc (n + 2)).Qubit))
    (W : Pos n → ZMod 2) (hW : Ly y b = ∑ α, s (b, α) • Xp α + cobd W) (k : Fin 2)
    (t : Fin (n + 2)) :
    Bil ax b y (Lp k t) = s (b, ax 0) * (if ax 1 = k then 1 else 0) := by
  obtain ⟨W', hW'⟩ := Lp_class (n := n) k t
  have hm := lattice_main ax ![fun α => s (b, α), fun α => if α = k then 1 else 0] ![W, W']
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hm
  rw [phys_bil, hW, hW', hm]

end CNOTsec

lemma slot_T {N : ℕ} (a k : Fin 2) (μf : Fin 2 → Fin 2) (vf : Fin 2 → Pos n)
    (Qf : Option (Fin 2 × Pos n) → Fin N × (tc (n + 2)).Qubit)
    (hQ : ∀ x x', Qf (some x) = Qf (some x') → x = x') (q : Fin N × (tc (n + 2)).Qubit)
    (T : Finset (Pos n × Fin 2))
    (hT : ∀ i ∈ T, (pe a k (μf i.2) (i.1 + vf i.2)).isSome ∧ Qf (pe a k (μf i.2) (i.1 + vf i.2)) = q) :
    T.card ≤ 64 := by
  classical
  rcases T.eq_empty_or_nonempty with h | ⟨i0, hi0⟩
  · rw [h]; simp
  obtain ⟨x0, hx0⟩ := Option.isSome_iff_exists.mp (hT i0 hi0).1
  have hall : ∀ i ∈ T, pe a k (μf i.2) (i.1 + vf i.2) = some x0 := by
    intro i hi
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hT i hi).1
    have e1 := (hT i hi).2
    have e0 := (hT i0 hi0).2
    rw [hx] at e1; rw [hx0] at e0
    rw [hx, hQ x x0 (e1.trans e0.symm)]
  have hsub : T ⊆ Finset.univ.filter (fun i : Pos n × Fin 2 =>
      pe a k (μf i.2) (i.1 + vf i.2) = some x0) := by
    intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hall i hi
  refine le_trans (Finset.card_le_card hsub) ?_
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  calc _ ≤ ∑ _jj : Fin 2, 32 := by
        apply Finset.sum_le_sum
        intro jj _
        rw [← Finset.card_filter]
        calc _ = (Finset.univ.filter (fun r => pe a k (μf jj) r = some x0)).card := by
              convert shift_card (vf jj) (fun r => pe a k (μf jj) r = some x0)
          _ ≤ 32 := pe_fiber a k (μf jj) x0
    _ = 64 := by simp

lemma pi_other (a k : Fin 2) : pi a k (1 - a) ≠ k := by
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases k with rfl | rfl <;> decide

lemma pe_range (a k μ : Fin 2) (r : Pos n) (x : Fin 2 × Pos n) (hx : pe a k μ r = some x) :
    (x.2 (1 - a)).val ≤ (n + 2) / 4 := by
  have hg : ∀ r' : Pos n, ((g a k r') (1 - a)).val ≤ (n + 2) / 4 := by
    intro r'
    unfold g
    rw [if_neg (pi_other a k), h_val]
    unfold hv
    have := (r' (pi a k (1 - a))).isLt
    omega
  unfold pe at hx
  split_ifs at hx
  · rw [← Option.some.inj hx]; exact hg r
  · rw [← Option.some.inj hx]; exact hg r
  · rw [← Option.some.inj hx]; exact hg (r + e μ)

lemma mOf_val : (mOf : Fin (n + 2)).val = 2 * ((n + 2) / 4) + 1 := by
  simp only [mOf, finOf]
  apply Nat.mod_eq_of_lt
  omega

lemma AT_invol {Q ι : Type} [Fintype Q] (ctl tgt : ι → Q) (S : Finset ι)
    (hdis : ∀ i ∈ S, ∀ j ∈ S, ctl i ≠ tgt j) (y : Cfg Q) :
    AT ctl tgt S (AT ctl tgt S y) = y := by
  have hx : ∀ i ∈ S, AT ctl tgt S y (ctl i) = y (ctl i) :=
    fun i hi => AT_ctl ctl tgt S y (ctl i) (fun j hj => hdis i hi j hj)
  calc AT ctl tgt S (AT ctl tgt S y) =
        AT ctl tgt S y + ∑ i ∈ S, Pi.single (tgt i) (AT ctl tgt S y (ctl i)) := rfl
    _ = AT ctl tgt S y + ∑ i ∈ S, Pi.single (tgt i) (y (ctl i)) := by
        rw [Finset.sum_congr rfl (fun i hi => by rw [hx i hi])]
    _ = y := by
        unfold AT
        funext z
        rw [Pi.add_apply, Pi.add_apply, add_assoc, zmod2_add_self, add_zero]

lemma Fs_ne {L : Type} (q q' : L) (s0 : L → ZMod 2) (r : L) (hr : r ≠ q') :
    ((s0 + Pi.single q' (s0 q) : L → ZMod 2) r) = s0 r := by
  simp [Pi.single, Function.update, hr]

lemma Fs_eq {L : Type} (q q' : L) (s0 : L → ZMod 2) :
    ((s0 + Pi.single q' (s0 q) : L → ZMod 2) q') = s0 q' + s0 q := by
  simp [Pi.single, Function.update]

lemma Fs_invol {L : Type} (q q' : L) (hqq : q ≠ q') (s0 : L → ZMod 2) :
    (s0 + Pi.single q' (s0 q)) + Pi.single q' ((s0 + Pi.single q' (s0 q) : L → ZMod 2) q) = s0 := by
  rw [Fs_ne q q' s0 q hqq]
  funext r
  simp only [Pi.add_apply]
  rw [add_assoc, zmod2_add_self, add_zero]

theorem coset_step {N : ℕ} (a t : Fin 2) (b b' : Fin N) (s s' : Cfg (Fin N × Fin 2))
    (y : Cfg (Fin N × (tc (n + 2)).Qubit))
    (h1 : ∀ b'' α, (b'', α) ≠ (b', t) → s' (b'', α) = s (b'', α))
    (h2 : s' (b', t) = s (b', t) + s (b, a))
    (hy : InCoset s y) :
    InCoset s' (AT (ctlF ![a, 1 - t] b) (tgtF ![a, 1 - t] b') (GS (n := n) ![a, 1 - t]) y) := by
  intro b''
  obtain ⟨Wb, hWb⟩ := hy b
  have hYc : IsCoc (pull ((![a, 1 - t] : Fin 2 → Fin 2) 0) 0 (Ly y b)) := by
    rw [hWb, pull_add, pull_sum, pull_cobd]
    exact isCoc_add (isCoc_sum _ _ (fun α _ => by rw [pull_smul]; exact isCoc_smul _ (isCoc_pullXp _ _ _)))
      (isCoc_cobd _)
  by_cases hb : b'' = b'
  · subst hb
    obtain ⟨W, hW⟩ := hy b''
    let Φ : Coch n := fun ν r => Bil ![a, 1 - t] b y (dq (1 - ν, cc - r))
    obtain ⟨W2, hW2⟩ := classify Φ (Phi_coc ![a, 1 - t] b y hYc)
    have hh0 : hol0 Φ = s (b, a) * (if 1 - t = 1 then 1 else 0) := by
      show ∑ i, Bil ![a, 1 - t] b y (dq (1 - 0, cc - ![i, 0])) = _
      rw [show (1 : Fin 2) - 0 = 1 from rfl, ← Bil_sum, sum_dq_row, Bil_Lp _ b s y Wb hWb]
      rfl
    have hh1 : hol1 Φ = s (b, a) * (if 1 - t = 0 then 1 else 0) := by
      show ∑ j, Bil ![a, 1 - t] b y (dq (1 - 1, cc - ![0, j])) = _
      rw [show (1 : Fin 2) - 1 = 0 from rfl, ← Bil_sum, sum_dq_col, Bil_Lp _ b s y Wb hWb]
      rfl
    refine ⟨W + W2, ?_⟩
    funext μ p
    have hl : Ly (AT (ctlF ![a, 1 - t] b) (tgtF ![a, 1 - t] b'') (GS ![a, 1 - t]) y) b'' μ p =
        Ly y b'' μ p + Φ μ p := AT_lat ![a, 1 - t] b b'' y μ p
    rw [hl, hW, show Φ μ p = ((hol0 Φ • Xp 0 + hol1 Φ • Xp 1 + cobd W2 : Coch n) μ p) from by rw [← hW2]]
    rw [hh0, hh1, cobd_add]
    simp only [Pi.add_apply, Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rcases fin2_cases t with rfl | rfl
    · rw [h2, h1 b'' 1 (by simp)]
      simp only [show (1 : Fin 2) - 0 = 1 from rfl, if_pos rfl,
        show ((1 : Fin 2) = 0) = False from by simp, if_false, ite_true, mul_one, mul_zero]
      ring
    · rw [h2, h1 b'' 0 (by simp)]
      simp only [show (1 : Fin 2) - 1 = 0 from rfl, if_pos rfl,
        show ((0 : Fin 2) = 1) = False from by simp, if_false, ite_true, mul_one, mul_zero]
      ring
  · obtain ⟨W, hW⟩ := hy b''
    refine ⟨W, ?_⟩
    funext μ p
    have hl : Ly (AT (ctlF ![a, 1 - t] b) (tgtF ![a, 1 - t] b') (GS ![a, 1 - t]) y) b'' μ p =
        Ly y b'' μ p := AT_other ![a, 1 - t] b b' y b'' hb (qb μ p)
    rw [hl, hW]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro α _
    rw [h1 b'' α (fun h => hb (congrArg Prod.fst h))]

lemma cnot_logic {Y S : Type} (f : Y → Y) (F : S → S) (C : S → Y → Prop)
    (hf : ∀ y, f (f y) = y) (hF : ∀ s, F (F s) = s) (step : ∀ s y, C s y → C (F s) (f y))
    (s : S) (y : Y) : (C s (f y) ↔ C (F s) y) :=
  ⟨fun h => by have := step _ _ h; rwa [hf] at this,
   fun h => by have := step _ _ h; rwa [hF] at this⟩

lemma cc_apply (i : Fin 2) : (cc : Pos n) i = mOf := by fin_cases i <;> rfl

theorem main_cnot (n N : ℕ) (q q' : Fin N × Fin 2) (hqq : q ≠ q') :
    ∃ U : Op (Fin N × (tc (n + 2)).Qubit), HasDepthAtMost IsCNOTGate 257 U ∧
      Implements (blockLogState (tc (n + 2)) (tcXrep (n + 2)) N) U (cnotOp q q') := by
  obtain ⟨b, a⟩ := q
  obtain ⟨b', t⟩ := q'
  have hdis : ∀ i ∈ GS (n := n) ![a, 1 - t], ∀ j ∈ GS (n := n) ![a, 1 - t],
      ctlF ![a, 1 - t] b i ≠ tgtF ![a, 1 - t] b' j := by
    intro i hi j hj h
    by_cases hb : b = b'
    · subst hb
      have hat : a ≠ t := fun h' => hqq (by rw [h'])
      have h1t : 1 - t = a := by
        rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases t with rfl | rfl <;> simp_all
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2.1
      obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hj).2.2
      have hq := congrArg Prod.snd h
      simp only [ctlF, tgtF, hx, hx', qo, tqo] at hq
      have h2 := (qb_inj hq).2
      have r1 := pe_range _ _ _ _ x hx
      have r2 := pe_range _ _ _ _ x' hx'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, h1t] at r1 r2
      have h3 := congrFun h2 (1 - a)
      rw [Pi.sub_apply, cc_apply] at h3
      have hle : x'.2 (1 - a) ≤ mOf := by
        rw [Fin.le_iff_val_le_val, mOf_val]; omega
      have h4 := congrArg Fin.val h3
      rw [Fin.sub_val_of_le hle, mOf_val] at h4
      omega
    · exact hb (congrArg Prod.fst h)
  refine ⟨permOp (AT (ctlF ![a, 1 - t] b) (tgtF ![a, 1 - t] b') (GS ![a, 1 - t])), ?_, ?_⟩
  · have := hasDepth_cnot (GS (n := n) ![a, 1 - t]) (ctlF ![a, 1 - t] b) (tgtF ![a, 1 - t] b')
      hdis 64
      (fun qq T hT hTq => slot_T (![a, 1 - t] 0) 0 (fun jj => sg jj 0) (fun _ => 0)
        (fun o => (b, qo o)) (fun x x' h => by
          have := qb_inj (congrArg Prod.snd h); exact Prod.ext this.1 this.2) qq T
        (fun i hi => by
          simp only [add_zero]
          exact ⟨(Finset.mem_filter.mp (hT hi)).2.1, hTq i hi⟩))
      (fun qq T hT hTq => slot_T (![a, 1 - t] 1) 1 (fun jj => sg jj 1) (fun jj => e (sg jj 0))
        (fun o => (b', tqo o)) (fun x x' h => by
          have := qb_inj (congrArg Prod.snd h)
          refine Prod.ext ?_ ?_
          · have h1 := this.1; rw [sub_right_inj] at h1; exact h1
          · have h1 := this.2; rw [sub_right_inj] at h1; exact h1) qq T
        (fun i hi => ⟨(Finset.mem_filter.mp (hT hi)).2.2, hTq i hi⟩))
    exact this
  · rw [cnotOp_eq]
    refine implements_perm _ _ _ (AT_invol _ _ _ hdis) ?_
    intro s y
    rw [bls_eq, bls_eq]
    exact if_congr (cnot_logic _ _ InCoset (AT_invol _ _ _ hdis) (Fs_invol (b, a) (b', t) hqq)
      (fun s0 y0 h => coset_step a t b b' s0 _ y0 (fun b'' α hne => Fs_ne (b, a) (b', t) s0 _ hne)
        (Fs_eq (b, a) (b', t) s0) h) s y) rfl rfl

/-! ## Hadamard layers, rlbelings, composition -/

section HadGen

variable {Q : Type} [Fintype Q]

lemma hprod_list (l : List Q) (hl : l.Nodup) (s t : Cfg Q) :
    (l.map hOp).prod s t = if (∀ r, r ∉ l → s r = t r) then
      ∏ x ∈ l.toFinset, (((Real.sqrt 2)⁻¹ : ℂ) * sgn2 (s x * t x)) else 0 := by
  induction l generalizing s with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.not_mem_nil, not_false_eq_true, forall_const,
      List.toFinset_nil, Finset.prod_empty]
    by_cases h : s = t
    · subst h; simp
    · rw [Matrix.one_apply_ne h, if_neg (fun h' => h (funext h'))]
  | cons x l ih =>
    have hx : x ∉ l := (List.nodup_cons.mp hl).1
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    let u : Cfg Q := Function.update s x (t x)
    rw [Finset.sum_eq_single u]
    · rw [ih (List.nodup_cons.mp hl).2 u]
      simp only [hOp, Matrix.of_apply]
      have h1 : ∀ r, r ≠ x → s r = u r := fun r hr => (Function.update_of_ne hr _ _).symm
      rw [if_pos h1]
      have hux : u x = t x := Function.update_self _ _ _
      by_cases hc : ∀ r, r ∉ l → u r = t r
      · have hc' : ∀ r, r ∉ x :: l → s r = t r := by
          intro r hr
          rw [List.mem_cons, not_or] at hr
          rw [← hc r hr.2]; exact h1 r hr.1
        rw [if_pos hc, if_pos hc', List.toFinset_cons, Finset.prod_insert (by simpa using hx), hux]
        congr 1
        apply Finset.prod_congr rfl
        intro y hy
        have hyx : y ≠ x := fun h' => hx (h' ▸ List.mem_toFinset.mp hy)
        rw [show u y = s y from Function.update_of_ne hyx _ _]
      · have hc' : ¬ ∀ r, r ∉ x :: l → s r = t r := by
          intro h'; apply hc; intro r hr
          by_cases hrx : r = x
          · rw [hrx, hux]
          · rw [show u r = s r from Function.update_of_ne hrx _ _]
            exact h' r (by simp [hrx, hr])
        rw [if_neg hc, if_neg hc', mul_zero]
    · intro u' _ hu'
      simp only [hOp, Matrix.of_apply]
      rw [ih (List.nodup_cons.mp hl).2 u']
      by_cases h1 : ∀ r, r ≠ x → s r = u' r
      · by_cases h2 : ∀ r, r ∉ l → u' r = t r
        · exfalso; apply hu'
          funext r
          show u' r = Function.update s x (t x) r
          by_cases hrx : r = x
          · rw [hrx, Function.update_self]; exact h2 x hx
          · rw [Function.update_of_ne hrx]; exact (h1 r hrx).symm
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- the layer of Hadamards on every qubit -/
def Hall : Op Q := ((Finset.univ : Finset Q).toList.map hOp).prod

lemma Hall_apply (s t : Cfg Q) :
    (Hall : Op Q) s t = ∏ x, (((Real.sqrt 2)⁻¹ : ℂ) * sgn2 (s x * t x)) := by
  unfold Hall
  rw [hprod_list _ (Finset.nodup_toList _), if_pos (fun r hr => absurd (Finset.mem_toList.mpr
    (Finset.mem_univ r)) hr), Finset.toList_toFinset]

lemma Hall_depth (G : Gate Q → Prop) (hG : ∀ x, G ⟨{x}, hOp x⟩) : HasDepthAtMost G 1 (Hall : Op Q) := by
  refine ⟨[(Finset.univ : Finset Q).toList.map (fun x => (⟨{x}, hOp x⟩ : Gate Q))], ?_, by simp, ?_⟩
  · intro L hL
    rw [List.mem_singleton] at hL; subst hL
    constructor
    · intro g hg; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hg; exact hG x
    · rw [List.pairwise_map]
      apply List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList _)
      intro i _ j _ hij
      simpa using hij
  · simp [circuitOp, layerOp, Hall, List.map_map, Function.comp_def]

lemma implements_mul {L : Type} [Fintype L] (st : Cfg L → State Q) (U1 U2 : Op Q) (G1 G2 : Op L)
    (h1 : Implements st U1 G1) (h2 : Implements st U2 G2) : Implements st (U2 * U1) (G2 * G1) := by
  intro s
  have h2' : ∀ u, U2 *ᵥ st u = ∑ t, G2 t u • st t := h2
  rw [← Matrix.mulVec_mulVec, h1 s, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, h2', Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro w _
  rw [← Finset.sum_smul, Matrix.mul_apply]
  congr 1
  apply Finset.sum_congr rfl; intro u _; ring

lemma hasDepth_weaken (G G' : Gate Q → Prop) (hG : ∀ g, G g → G' g) (D : ℕ) (U : Op Q)
    (h : HasDepthAtMost G D U) : HasDepthAtMost G' D U := by
  obtain ⟨Ls, hLs, hl, rfl⟩ := h
  exact ⟨Ls, fun L hL => ⟨fun g hg => hG g ((hLs L hL).1 g hg), (hLs L hL).2⟩, hl, rfl⟩

end HadGen

section Relab

variable {Q : Type} [Fintype Q] (σ : Q ≃ Q)

def rlb (U : Op Q) : Op Q := Matrix.of fun s t => U (s ∘ σ) (t ∘ σ)

def cfgEquiv : Cfg Q ≃ Cfg Q := ⟨fun u => u ∘ σ, fun u => u ∘ σ.symm,
  fun u => by funext x; simp, fun u => by funext x; simp⟩

lemma rlb_mul (U V : Op Q) : rlb σ (U * V) = rlb σ U * rlb σ V := by
  ext s t
  simp only [rlb, Matrix.mul_apply, Matrix.of_apply]
  exact (Equiv.sum_comp (cfgEquiv σ) (fun u => U (s ∘ σ) u * V u (t ∘ σ))).symm

lemma rlb_one : rlb σ (1 : Op Q) = 1 := by
  ext s t
  simp only [rlb, Matrix.of_apply, Matrix.one_apply]
  have : (s ∘ σ = t ∘ σ) ↔ s = t := ⟨fun h => by
    funext x; have := congrFun h (σ.symm x); simpa using this, fun h => by rw [h]⟩
  by_cases h : s = t
  · rw [if_pos h, if_pos (this.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (this.mp h'))]

lemma rlb_list (l : List (Op Q)) : rlb σ l.prod = (l.map (rlb σ)).prod := by
  induction l with
  | nil => simp [rlb_one]
  | cons a l ih => simp [rlb_mul, ih]

lemma rlb_dZ (P : Cfg Q → ZMod 4) : rlb σ (dZ P) = dZ (fun z => P (z ∘ σ)) := by
  ext s t
  simp only [rlb, dZ, Matrix.of_apply, Matrix.diagonal_apply]
  have : (s ∘ σ = t ∘ σ) ↔ s = t := ⟨fun h => by
    funext x; have := congrFun h (σ.symm x); simpa using this, fun h => by rw [h]⟩
  by_cases h : s = t
  · rw [if_pos h, if_pos (this.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (this.mp h'))]

def rlbGate (g : Gate Q) : Gate Q := ⟨g.supp.map σ.toEmbedding, rlb σ g.op⟩

lemma hasDepth_rlb (G : Gate Q → Prop) (hG : ∀ g, G g → G (rlbGate σ g)) (D : ℕ) (U : Op Q)
    (h : HasDepthAtMost G D U) : HasDepthAtMost G D (rlb σ U) := by
  obtain ⟨Ls, hLs, hl, rfl⟩ := h
  refine ⟨Ls.map (fun L => L.map (rlbGate σ)), ?_, by simpa using hl, ?_⟩
  · intro L hL
    obtain ⟨L0, hL0, rfl⟩ := List.mem_map.mp hL
    constructor
    · intro g hg; obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg; exact hG g0 ((hLs L0 hL0).1 g0 hg0)
    · rw [List.pairwise_map]
      refine List.Pairwise.imp ?_ (hLs L0 hL0).2
      intro g g' hd
      simp only [rlbGate]
      exact (Finset.disjoint_map _).mpr hd
  · unfold circuitOp layerOp
    rw [rlb_list, List.map_reverse, List.map_map, List.map_map]
    congr 2
    apply List.map_congr_left
    intro L _
    simp only [Function.comp_apply, rlb_list, List.map_map]
    rfl

lemma rlb_sOp (x : Q) : rlb σ (sOp x) = sOp (σ x) := by
  rw [sOp_eq_dZ, rlb_dZ, sOp_eq_dZ]; rfl

lemma rlb_sdagOp (x : Q) : rlb σ (sdagOp x) = sdagOp (σ x) := by
  rw [sdagOp_eq_dZ, rlb_dZ, sdagOp_eq_dZ]; rfl

lemma rlb_czOp (x x' : Q) : rlb σ (czOp x x') = czOp (σ x) (σ x') := by
  rw [czOp_eq_dZ, rlb_dZ, czOp_eq_dZ]; rfl

lemma rlb_gateS (G : Gate Q → Prop) (hG : G = fun g => IsCZGate g ∨ IsSGate g ∨ IsSdagGate g) :
    ∀ g, G g → G (rlbGate σ g) := by
  subst hG
  rintro g (⟨x, x', hne, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩)
  · left; refine ⟨σ x, σ x', fun h => hne (σ.injective h), ?_⟩
    simp only [rlbGate, rlb_czOp]
    congr 1
    ext z; simp
  · right; left; refine ⟨σ x, ?_⟩
    simp only [rlbGate, rlb_sOp]
    congr 1
  · right; right; refine ⟨σ x, ?_⟩
    simp only [rlbGate, rlb_sdagOp]
    congr 1

end Relab

/-! ## Fourier analysis of the logical states -/

def eQ : Fin 2 × Pos n ≃ (tc (n + 2)).Qubit :=
  Equiv.ofBijective (fun mp => qb mp.1 mp.2)
    ⟨fun a b h => Prod.ext (qb_inj h).1 (qb_inj h).2, fun x => by
      obtain ⟨μ, p, h⟩ := qb_surj x; exact ⟨(μ, p), h.symm⟩⟩

lemma eQ_apply (μ : Fin 2) (p : Pos n) : eQ (μ, p) = qb μ p := rfl

lemma eQ_symm_qb (μ : Fin 2) (p : Pos n) : (eQ (n := n)).symm (qb μ p) = (μ, p) := by
  rw [← eQ_apply, Equiv.symm_apply_apply]

/-- the `ZX`-duality of the toric code on lattice edges -/
def tl (mp : Fin 2 × Pos n) : Fin 2 × Pos n := (1 - mp.1, -mp.2)

lemma tl_tl (mp : Fin 2 × Pos n) : tl (tl mp) = mp := by
  simp [tl, one_sub_fin2]

def tlE : Fin 2 × Pos n ≃ Fin 2 × Pos n := ⟨tl, tl, tl_tl, tl_tl⟩

def tauE (N : ℕ) : (Fin N × (tc (n + 2)).Qubit) ≃ (Fin N × (tc (n + 2)).Qubit) :=
  Equiv.prodCongr (Equiv.refl _) (eQ.symm.trans (tlE.trans eQ))

lemma tauE_qb {N : ℕ} (b : Fin N) (μ : Fin 2) (p : Pos n) :
    tauE N (b, qb μ p) = (b, qb (1 - μ) (-p)) := by
  simp [tauE, eQ_symm_qb, tlE, tl, eQ_apply]

lemma tauE_tauE {N : ℕ} (x : Fin N × (tc (n + 2)).Qubit) : tauE N (tauE N x) = x := by
  obtain ⟨b, q⟩ := x
  obtain ⟨μ, p, rfl⟩ := qb_surj q
  rw [tauE_qb, tauE_qb, one_sub_fin2, neg_neg]

def tauL (V : Coch n) : Coch n := fun μ p => V (1 - μ) (-p)

lemma Ly_tau {N : ℕ} (y : Cfg (Fin N × (tc (n + 2)).Qubit)) (b : Fin N) :
    Ly (y ∘ tauE N) b = tauL (Ly y b) := by
  funext μ p; simp [Ly, tauL, tauE_qb]

/-- the boundary of a `0`-chain of the lattice -/
def bdry (V : Coch n) (q : Pos n) : ZMod 2 := V 0 q + V 0 (q - e 0) + V 1 q + V 1 (q - e 1)

lemma isCoc_tauL_iff (V : Coch n) : IsCoc (tauL V) ↔ ∀ q, bdry V q = 0 := by
  constructor
  · intro h q
    have := h 0 1 (-q)
    simp only [tauL, show (1 : Fin 2) - 0 = 1 from rfl, show (1 : Fin 2) - 1 = 0 from rfl,
      neg_neg, neg_add] at this
    unfold bdry
    rw [show q + -e 1 = q - e 1 by abel, show q + -e 0 = q - e 0 by abel] at this
    linear_combination this
  · intro h μ ν p
    rcases fin2_cases μ with rfl | rfl <;> rcases fin2_cases ν with rfl | rfl
    · exact zmod2_four _ _
    · have := h (-p)
      simp only [tauL, show (1 : Fin 2) - 0 = 1 from rfl, show (1 : Fin 2) - 1 = 0 from rfl,
        neg_add]
      unfold bdry at this
      rw [show -p - e 1 = -p + -e 1 by abel, show -p - e 0 = -p + -e 0 by abel] at this
      linear_combination this
    · have := h (-p)
      simp only [tauL, show (1 : Fin 2) - 0 = 1 from rfl, show (1 : Fin 2) - 1 = 0 from rfl,
        neg_add]
      unfold bdry at this
      rw [show -p - e 1 = -p + -e 1 by abel, show -p - e 0 = -p + -e 0 by abel] at this
      linear_combination this
    · exact zmod2_four _ _

def pairC (V A : Coch n) : ZMod 2 := ∑ μ, ∑ p, V μ p * A μ p

lemma pairC_cobd (V : Coch n) (w : Pos n → ZMod 2) :
    pairC V (cobd w) = ∑ p, w p * bdry V p := by
  unfold pairC cobd bdry
  simp only [Fin.sum_univ_two, mul_add, Finset.sum_add_distrib]
  have h0 : ∑ p : Pos n, V 0 p * w (p + e 0) = ∑ p, V 0 (p - e 0) * w p := by
    rw [← shift_sum (e 0) (fun p => V 0 (p - e 0) * w p)]; simp
  have h1 : ∑ p : Pos n, V 1 p * w (p + e 1) = ∑ p, V 1 (p - e 1) * w p := by
    rw [← shift_sum (e 1) (fun p => V 1 (p - e 1) * w p)]; simp
  rw [h0, h1]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro p _; ring

lemma pairC_X0 (V : Coch n) : pairC V (Xp 0) = ∑ j, V 0 ![0, j] := by
  unfold pairC Xp
  rw [Fin.sum_univ_two]
  simp only [show ((1 : Fin 2) = 0) = False from by decide, false_and, if_false, mul_zero,
    Finset.sum_const_zero, add_zero, true_and, pc, if_neg (show (0 : Fin 2) ≠ 1 by decide),
    mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun p => p 1) (fun j => ![0, j])
  · intro p _; exact Finset.mem_univ _
  · intro j _; simp
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact pos_ext (by simp [hp]) (by simp)
  · intro j _; simp
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    congr 1; exact pos_ext (by simp [hp]) (by simp)

lemma pairC_X1 (V : Coch n) : pairC V (Xp 1) = ∑ i, V 1 ![i, Fin.last (n + 1)] := by
  unfold pairC Xp
  rw [Fin.sum_univ_two]
  simp only [show ((0 : Fin 2) = 1) = False from by decide, false_and, if_false, mul_zero,
    Finset.sum_const_zero, zero_add, true_and, pc, if_pos rfl, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun p => p 0) (fun i => ![i, Fin.last (n + 1)])
  · intro p _; exact Finset.mem_univ _
  · intro j _; simp
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact pos_ext (by simp) (by simp [hp])
  · intro j _; simp
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    congr 1; exact pos_ext (by simp) (by simp [hp])

lemma sgn2_add (a b : ZMod 2) : sgn2 (a + b) = sgn2 a * sgn2 b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn2, show (1 + 1 : ZMod 2) = 0 from rfl]

lemma sgn2_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) : sgn2 (∑ i ∈ s, f i) = ∏ i ∈ s, sgn2 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [sgn2]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn2_add, ih]

lemma char_sum {J : Type} [Fintype J] [DecidableEq J] (a : J → ZMod 2) :
    ∑ w : J → ZMod 2, sgn2 (∑ j, w j * a j) = if (∀ j, a j = 0) then (2 : ℂ) ^ (Fintype.card J) else 0 := by
  simp only [sgn2_sum]
  rw [← Fintype.prod_sum (fun j x => sgn2 (x * a j))]
  have h1 : ∀ j, ∑ x : ZMod 2, sgn2 (x * a j) = if a j = 0 then 2 else 0 := by
    intro j
    have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact zmod2_cases x
    rw [hu, Finset.sum_pair (by decide)]
    rcases zmod2_cases (a j) with h | h <;> rw [h] <;> simp [sgn2] <;> norm_num
  simp only [h1]
  rw [Finset.prod_ite_zero]
  simp [Finset.prod_const, Finset.card_univ]

section Emb

variable {N : ℕ}

def dotC (v y : Cfg (Fin N × (tc (n + 2)).Qubit)) : ZMod 2 := ∑ x, v x * y x

def emb (A : Fin N → Coch n) : Cfg (Fin N × (tc (n + 2)).Qubit) :=
  fun x => A x.1 ((eQ (n := n)).symm x.2).1 ((eQ (n := n)).symm x.2).2

lemma Ly_emb (A : Fin N → Coch n) (b : Fin N) : Ly (emb A) b = A b := by
  funext μ p; simp [Ly, emb, eQ_symm_qb]

lemma emb_Ly (y : Cfg (Fin N × (tc (n + 2)).Qubit)) : emb (fun b => Ly y b) = y := by
  funext x
  obtain ⟨b, q⟩ := x
  obtain ⟨μ, p, rfl⟩ := qb_surj q
  simp [emb, Ly, eQ_symm_qb]

lemma dotC_emb (v : Cfg (Fin N × (tc (n + 2)).Qubit)) (A : Fin N → Coch n) :
    dotC v (emb A) = ∑ b, pairC (Ly v b) (A b) := by
  unfold dotC pairC
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro b _
  rw [← Equiv.sum_comp (eQ (n := n))]
  rw [Fintype.sum_prod_type]
  simp [emb, Ly, eQ_apply, eQ_symm_qb]

def Ecfg (t : Cfg (Fin N × Fin 2)) (w : Fin N × Pos n → ZMod 2) : Cfg (Fin N × (tc (n + 2)).Qubit) :=
  emb (fun b => ∑ α, t (b, α) • Xp α + cobd (fun p => w (b, p)))

lemma inCoset_iff (t : Cfg (Fin N × Fin 2)) (y : Cfg (Fin N × (tc (n + 2)).Qubit)) :
    InCoset t y ↔ ∃ w, Ecfg t w = y := by
  constructor
  · intro h
    choose W hW using h
    refine ⟨fun bp => W bp.1 bp.2, ?_⟩
    rw [← emb_Ly y]
    unfold Ecfg
    congr 1; funext b; rw [hW b]
  · rintro ⟨w, rfl⟩ b
    exact ⟨fun p => w (b, p), by rw [Ecfg, Ly_emb]⟩

lemma cobd_kernel (u : Pos n → ZMod 2) (hu : cobd u = 0) (p : Pos n) : u p = u 0 := by
  have h0 : ∀ q : Pos n, u (q + e 0) = u q := by
    intro q; have := congrFun (congrFun hu 0) q; simp only [cobd, Pi.zero_apply] at this
    exact eq_of_add_zero' _ _ this
  have h1 : ∀ q : Pos n, u (q + e 1) = u q := by
    intro q; have := congrFun (congrFun hu 1) q; simp only [cobd, Pi.zero_apply] at this
    exact eq_of_add_zero' _ _ this
  have hcol : ∀ (i : Fin (n + 2)) (k : ℕ), u ![i, finOf k] = u ![i, 0] := by
    intro i k
    induction k with
    | zero => rfl
    | succ k ih => rw [finOf_succ, ← vec_add_e1, h1, ih]
  have hrow : ∀ k : ℕ, u ![finOf k, 0] = u ![0, 0] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [finOf_succ, ← vec_add_e0, h0, ih]
  rw [← vec_eta p, ← finOf_val (p 1), hcol, ← finOf_val (p 0), hrow]
  congr 1; exact pos_ext (by simp) (by simp)

end Emb

section Fourier

variable {N : ℕ}

lemma Ecfg_eq_iff (t : Cfg (Fin N × Fin 2)) (w w0 : Fin N × Pos n → ZMod 2) :
    Ecfg t w = Ecfg t w0 ↔ ∀ b p, w (b, p) + w0 (b, p) = w (b, 0) + w0 (b, 0) := by
  constructor
  · intro h b p
    have h1 := congrArg (fun y => Ly y b) h
    simp only [Ecfg, Ly_emb] at h1
    have h2 : cobd (fun p => w (b, p) + w0 (b, p)) = 0 := by
      have : cobd (fun p => w (b, p)) = cobd (fun p => w0 (b, p)) := add_left_cancel h1
      funext μ q
      have := congrFun (congrFun this μ) q
      simp only [cobd, Pi.zero_apply] at this ⊢
      linear_combination this + (w0 (b, q + e μ) + w0 (b, q)) * h2z
    exact cobd_kernel _ h2 p
  · intro h
    unfold Ecfg
    congr 1; funext b
    congr 1
    funext μ q
    simp only [cobd]
    have h1 := h b (q + e μ)
    have h2 := h b q
    linear_combination h1 + h2 + (-w0 (b, q + e μ) - w0 (b, q) + w (b, 0) + w0 (b, 0)) * h2z

lemma card_fiber (t : Cfg (Fin N × Fin 2)) (w0 : Fin N × Pos n → ZMod 2) :
    (Finset.univ.filter (fun w => Ecfg t w = Ecfg t w0)).card = 2 ^ N := by
  have hc : (Finset.univ : Finset (Fin N → ZMod 2)).card = 2 ^ N := by simp
  rw [← hc]
  apply Finset.card_nbij' (fun w => fun b => w (b, 0) + w0 (b, 0)) (fun k => fun bp => w0 bp + k bp.1)
  · intro w _; exact Finset.mem_univ _
  · intro k _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    rw [Ecfg_eq_iff]
    intro b p
    linear_combination (w0 (b, p) - w0 (b, 0)) * h2z
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw
    rw [Ecfg_eq_iff] at hw
    funext bp
    have := hw bp.1 bp.2
    simp only
    linear_combination -this + (w0 bp) * h2z
  · intro k _
    funext b
    simp only
    linear_combination (w0 (b, 0)) * h2z

lemma sum_coset (t : Cfg (Fin N × Fin 2)) (f : Cfg (Fin N × (tc (n + 2)).Qubit) → ℂ) :
    ∑ w, f (Ecfg t w) = (2 : ℂ) ^ N * ∑ y, (if InCoset t y then f y else 0) := by
  rw [← Finset.sum_fiberwise Finset.univ (Ecfg t) (fun w => f (Ecfg t w)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : InCoset t y
  · rw [if_pos hy]
    obtain ⟨w0, hw0⟩ := (inCoset_iff t y).mp hy
    rw [Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [← hw0, card_fiber t w0]
    simp
  · rw [if_neg hy, mul_zero]
    apply Finset.sum_eq_zero
    intro w hw
    exact absurd ((inCoset_iff t y).mpr ⟨w, (Finset.mem_filter.mp hw).2⟩) hy

end Fourier

lemma neg_vec (x y : Fin (n + 2)) : -(![x, y] : Pos n) = ![-x, -y] := by
  funext i; fin_cases i <;> simp

lemma hol1_tauL (V : Coch n) : hol1 (tauL V) = ∑ j, V 0 ![0, j] := by
  unfold hol1 tauL
  simp only [show (1 : Fin 2) - 1 = 0 from rfl, neg_vec, neg_zero]
  exact Equiv.sum_comp (Equiv.neg _) (fun j => V 0 ![0, j])

lemma hol0_tauL (V : Coch n) : hol0 (tauL V) = ∑ i, V 1 ![i, 0] := by
  unfold hol0 tauL
  simp only [show (1 : Fin 2) - 0 = 1 from rfl, neg_vec, neg_zero]
  exact Equiv.sum_comp (Equiv.neg _) (fun i => V 1 ![i, 0])

lemma zero_sub_one_fin : (0 : Fin (n + 2)) - 1 = Fin.last (n + 1) := by
  apply Fin.ext
  rw [Fin.sub_def]
  simp

lemma neg_one_fin : (-1 : Fin (n + 2)) = Fin.last (n + 1) := by
  rw [← zero_sub, zero_sub_one_fin]

lemma row_last (V : Coch n) (h : ∀ q, bdry V q = 0) :
    ∑ i, V 1 ![i, Fin.last (n + 1)] = ∑ i, V 1 ![i, 0] := by
  have hv : ∀ i : Fin (n + 2), V 0 ![i, 0] + V 0 ![i - 1, 0] + V 1 ![i, 0] +
      V 1 ![i, Fin.last (n + 1)] = 0 := by
    intro i
    have := h ![i, 0]
    unfold bdry at this
    rw [show (![i, 0] : Pos n) - e 0 = ![i - 1, 0] by funext k; fin_cases k <;> simp [e_apply],
      show (![i, 0] : Pos n) - e 1 = ![i, Fin.last (n + 1)] by
        funext k; fin_cases k <;> simp [e_apply, neg_one_fin]] at this
    exact this
  have hs : ∑ i : Fin (n + 2), V 0 ![i - 1, 0] = ∑ i, V 0 ![i, 0] :=
    Equiv.sum_comp (Equiv.subRight 1) (fun i => V 0 ![i, 0])
  have := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hv i)
  simp only [Finset.sum_add_distrib, Finset.sum_const_zero, hs] at this
  apply eq_of_add_zero'
  linear_combination this - (∑ i, V 0 ![i, 0]) * h2z

lemma hol_of_coset {N : ℕ} (u : Cfg (Fin N × Fin 2)) (y : Cfg (Fin N × (tc (n + 2)).Qubit))
    (h : InCoset u y) (b : Fin N) : hol0 (Ly y b) = u (b, 0) ∧ hol1 (Ly y b) = u (b, 1) := by
  obtain ⟨W, hW⟩ := h b
  rw [hW, Fin.sum_univ_two]
  simp only [hol0_add, hol1_add, hol0_smul, hol1_smul, hol0_X0, hol0_X1, hol1_X0, hol1_X1,
    hol0_cobd, hol1_cobd]
  constructor <;> ring

lemma pairC_add (V A B : Coch n) : pairC V (A + B) = pairC V A + pairC V B := by
  simp only [pairC, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma pairC_smul (V A : Coch n) (c : ZMod 2) : pairC V (c • A) = c * pairC V A := by
  simp only [pairC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro μ _; apply Finset.sum_congr rfl; intro p _; ring

lemma card_qubit : Fintype.card (tc (n + 2)).Qubit = 2 * (n + 2) ^ 2 := by
  rw [← Fintype.card_congr (eQ (n := n))]
  simp [Fintype.card_prod, Fintype.card_fun, sq]

lemma sqrt2_inv_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem hall_bls {N : ℕ} (t : Cfg (Fin N × Fin 2)) (v : Cfg (Fin N × (tc (n + 2)).Qubit)) :
    (Hall *ᵥ blockLogState (tc (n + 2)) (tcXrep (n + 2)) N t) v =
      ∑ u, ((2 : ℂ)⁻¹ ^ N * sgn2 (∑ r, t r * u (r.1, 1 - r.2))) *
        blockLogState (tc (n + 2)) (tcXrep (n + 2)) N u (v ∘ tauE N) := by
  set c : ℂ := ((Real.sqrt 2 : ℂ)⁻¹)
  have hH : ∀ y, (Hall : Op (Fin N × (tc (n + 2)).Qubit)) v y =
      c ^ (Fintype.card (Fin N × (tc (n + 2)).Qubit)) * sgn2 (dotC v y) := by
    intro y
    rw [Hall_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, dotC, sgn2_sum]
  set A : ZMod 2 := ∑ b, (t (b, 0) * pairC (Ly v b) (Xp 0) + t (b, 1) * pairC (Ly v b) (Xp 1))
  set a : Fin N × Pos n → ZMod 2 := fun bp => bdry (Ly v bp.1) bp.2
  have hdot : ∀ w, dotC v (Ecfg t w) = A + ∑ bp, w bp * a bp := by
    intro w
    rw [Ecfg, dotC_emb, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _
    rw [pairC_add, pairC_cobd, Fin.sum_univ_two, pairC_add, pairC_smul, pairC_smul]
  have hL : (Hall *ᵥ blockLogState (tc (n + 2)) (tcXrep (n + 2)) N t) v =
      c ^ (Fintype.card (Fin N × (tc (n + 2)).Qubit)) * ((2 : ℂ) ^ N)⁻¹ *
        (sgn2 A * (if ∀ bp, a bp = 0 then (2 : ℂ) ^ (Fintype.card (Fin N × Pos n)) else 0)) := by
    have h0 : (Hall *ᵥ blockLogState (tc (n + 2)) (tcXrep (n + 2)) N t) v =
        ∑ y, (Hall : Op (Fin N × (tc (n + 2)).Qubit)) v y *
          blockLogState (tc (n + 2)) (tcXrep (n + 2)) N t y := rfl
    rw [h0]
    simp only [hH, bls_eq]
    have e1 : ∀ y, c ^ (Fintype.card (Fin N × (tc (n + 2)).Qubit)) * sgn2 (dotC v y) *
        (if InCoset t y then (1 : ℂ) else 0) = c ^ (Fintype.card (Fin N × (tc (n + 2)).Qubit)) *
        (if InCoset t y then sgn2 (dotC v y) else 0) := by
      intro y; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun y _ => e1 y), ← Finset.mul_sum]
    have e2 := sum_coset t (fun y => sgn2 (dotC v y))
    rw [show ∑ y, (if InCoset t y then sgn2 (dotC v y) else 0) =
        ((2 : ℂ) ^ N)⁻¹ * ∑ w, sgn2 (dotC v (Ecfg t w)) by
      rw [e2, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]]
    simp only [hdot, sgn2_add, ← Finset.mul_sum]
    rw [char_sum a]; ring
  rw [hL]
  by_cases hc : ∀ bp, a bp = 0
  · rw [if_pos hc]
    let u0 : Cfg (Fin N × Fin 2) := fun r =>
      if r.2 = 0 then hol0 (tauL (Ly v r.1)) else hol1 (tauL (Ly v r.1))
    have hcocyc : ∀ b, IsCoc (tauL (Ly v b)) := fun b => (isCoc_tauL_iff _).mpr (fun q => hc (b, q))
    have hin : InCoset u0 (v ∘ tauE N) := by
      intro b
      obtain ⟨W, hW⟩ := classify _ (hcocyc b)
      refine ⟨W, ?_⟩
      rw [Ly_tau, Fin.sum_univ_two]
      simp only [u0, if_pos rfl, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
      exact hW
    have huniq : ∀ u, InCoset u (v ∘ tauE N) → u = u0 := by
      intro u hu
      funext ⟨b, α⟩
      obtain ⟨h0, h1⟩ := hol_of_coset u _ hu b
      rw [Ly_tau] at h0 h1
      rcases fin2_cases α with rfl | rfl
      · simp only [u0, if_pos rfl]; exact h0.symm
      · simp only [u0, if_neg (show (1 : Fin 2) ≠ 0 by decide)]; exact h1.symm
    simp only [bls_eq]
    rw [Finset.sum_eq_single u0]
    · rw [if_pos hin, mul_one]
      have hA : A = ∑ r, t r * u0 (r.1, 1 - r.2) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro b _
        rw [Fin.sum_univ_two]
        simp only [u0, show (1 : Fin 2) - 0 = 1 from rfl, show (1 : Fin 2) - 1 = 0 from rfl,
          if_pos rfl, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
        rw [pairC_X0, pairC_X1, hol1_tauL, hol0_tauL, row_last _ (fun q => hc (b, q))]
      rw [← hA]
      have hcard1 : Fintype.card (Fin N × (tc (n + 2)).Qubit) = 2 * (N * (n + 2) ^ 2) := by
        rw [Fintype.card_prod, card_qubit]; simp; ring
      have hcard2 : Fintype.card (Fin N × Pos n) = N * (n + 2) ^ 2 := by
        simp [Fintype.card_prod, Fintype.card_fun, sq]
      rw [hcard1, hcard2, pow_mul, sqrt2_inv_sq, inv_pow, inv_pow]
      field_simp
    · intro u _ hu; rw [if_neg (fun h => hu (huniq u h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hc, mul_zero, mul_zero]
    symm; apply Finset.sum_eq_zero; intro u _
    rw [bls_eq, if_neg, mul_zero]
    intro hu
    apply hc
    intro bp
    obtain ⟨W, hW⟩ := hu bp.1
    rw [Ly_tau] at hW
    have hco : IsCoc (tauL (Ly v bp.1)) := by
      rw [hW]
      exact isCoc_add (isCoc_sum _ _ (fun α _ => isCoc_smul _ (isCoc_Xp α))) (isCoc_cobd _)
    exact (isCoc_tauL_iff _).mp hco bp.2

section Lop

variable {Q : Type} [Fintype Q]

def lop (x : Q) (m : Matrix (ZMod 2) (ZMod 2) ℂ) : Op Q :=
  Matrix.of fun s t => if (∀ r, r ≠ x → s r = t r) then m (s x) (t x) else 0

lemma lop_mul (x : Q) (m m' : Matrix (ZMod 2) (ZMod 2) ℂ) : lop x m * lop x m' = lop x (m * m') := by
  ext s t
  simp only [lop, Matrix.mul_apply, Matrix.of_apply]
  let F : Cfg Q → ℂ := fun u => (if ∀ r, r ≠ x → s r = u r then m (s x) (u x) else 0) *
    (if ∀ r, r ≠ x → u r = t r then m' (u x) (t x) else 0)
  have hinj : Function.Injective (fun v : ZMod 2 => Function.update s x v) := by
    intro v v' h; have := congrFun h x; simpa using this
  have h1 : ∑ u, F u = ∑ u ∈ (Finset.univ : Finset (ZMod 2)).image (fun v => Function.update s x v), F u := by
    symm; apply Finset.sum_subset (Finset.subset_univ _)
    intro u _ hu
    have : ¬ ∀ r, r ≠ x → s r = u r := by
      intro h; apply hu
      refine Finset.mem_image.mpr ⟨u x, Finset.mem_univ _, ?_⟩
      funext r; by_cases hr : r = x
      · subst hr; simp
      · rw [Function.update_of_ne hr]; exact h r hr
    simp only [F, if_neg this, zero_mul]
  show ∑ u, F u = _
  rw [h1, Finset.sum_image (fun v _ w _ h => hinj h)]
  have h2 : ∀ v, F (Function.update s x v) =
      m (s x) v * (if ∀ r, r ≠ x → s r = t r then m' v (t x) else 0) := by
    intro v
    simp only [F]
    rw [if_pos (fun r hr => (Function.update_of_ne hr _ _).symm), Function.update_self]
    congr 1
    have : (∀ r, r ≠ x → Function.update s x v r = t r) ↔ (∀ r, r ≠ x → s r = t r) := by
      constructor <;> intro h r hr <;> have := h r hr <;> simpa [Function.update_of_ne hr] using this
    simp only [this, Function.update_self]
  simp only [h2]
  by_cases hst : ∀ r, r ≠ x → s r = t r
  · simp only [if_pos hst, Matrix.mul_apply]
  · simp only [if_neg hst, mul_zero, Finset.sum_const_zero]

lemma hOp_lop (x : Q) : hOp x = lop x (fun a b => ((Real.sqrt 2)⁻¹ : ℂ) * sgn2 (a * b)) := rfl

lemma sdagOp_lop (x : Q) : sdagOp x =
    lop x (fun a b => if a = b then (if a = 0 then 1 else -Complex.I) else 0) := by
  ext s t
  simp only [sdagOp, lop, Matrix.diagonal_apply, Matrix.of_apply]
  by_cases h : s = t
  · subst h; simp
  · rw [if_neg h]
    by_cases h2 : ∀ r, r ≠ x → s r = t r
    · rw [if_pos h2, if_neg]; intro h3; apply h; funext r
      by_cases hr : r = x
      · rw [hr]; exact h3
      · exact h2 r hr
    · rw [if_neg h2]

lemma smul_one_lop (x : Q) (c : ℂ) : lop x (c • (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) = c • (1 : Op Q) := by
  ext s t
  simp only [lop, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : s = t
  · subst h; simp
  · rw [if_neg h, mul_zero]
    by_cases h2 : ∀ r, r ≠ x → s r = t r
    · rw [if_pos h2, if_neg, mul_zero]; intro h3; apply h; funext r
      by_cases hr : r = x
      · rw [hr]; exact h3
      · exact h2 r hr
    · rw [if_neg h2]

end Lop

/-- the global phase `e^{-iπ/4}` -/
def ph8 : ℂ := (1 - Complex.I) * ((Real.sqrt 2 : ℂ)⁻¹)

def Hm2 : Matrix (ZMod 2) (ZMod 2) ℂ := Matrix.of fun a b => ((Real.sqrt 2)⁻¹ : ℂ) * sgn2 (a * b)
def Sd2 : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun a b => if a = b then (if a = 0 then 1 else -Complex.I) else 0

lemma univ_zmod2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
  ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact zmod2_cases x

lemma mul2 (A B : Matrix (ZMod 2) (ZMod 2) ℂ) (a b : ZMod 2) :
    (A * B) a b = A a 0 * B 0 b + A a 1 * B 1 b := by
  rw [Matrix.mul_apply, univ_zmod2, Finset.sum_pair (by decide)]

lemma sdagH_cube : Sd2 * Hm2 * Sd2 * Hm2 * Sd2 * Hm2 = ph8 • 1 := by
  have hs : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := sqrt2_inv_sq
  set r : ℂ := ((Real.sqrt 2 : ℂ)⁻¹) with hr
  have h3 : r ^ 3 = r * (2 : ℂ)⁻¹ := by rw [pow_succ, hs, mul_comm]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have e00 : (Sd2 * Hm2) 0 0 = r := by rw [mul2]; simp [Sd2, Hm2, sgn2, hr]
  have e01 : (Sd2 * Hm2) 0 1 = r := by rw [mul2]; simp [Sd2, Hm2, sgn2, hr]
  have e10 : (Sd2 * Hm2) 1 0 = -Complex.I * r := by rw [mul2]; simp [Sd2, Hm2, sgn2, hr]
  have e11 : (Sd2 * Hm2) 1 1 = Complex.I * r := by rw [mul2]; simp [Sd2, Hm2, sgn2, hr]
  have hP : Sd2 * Hm2 * Sd2 * Hm2 * Sd2 * Hm2 = (Sd2 * Hm2) * (Sd2 * Hm2) * (Sd2 * Hm2) := by
    simp only [Matrix.mul_assoc]
  rw [hP]
  ext a b
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp only [mul2, e00, e01, e10, e11, Matrix.smul_apply, Matrix.one_apply, ph8, smul_eq_mul] <;>
    (try simp) <;> (try ring_nf) <;> (try simp only [Complex.I_sq, h3, hs]) <;> (try ring_nf) <;>
    (try simp only [Complex.I_sq, h3, hs]) <;> (try ring_nf)
  all_goals (simp only [← hr, hI3]; ring_nf)

theorem main_sP (n N : ℕ) (q : Fin N × Fin 2) :
    ∃ P : Cfg (Fin N × (tc (n + 2)).Qubit) → ZMod 4,
      HasDepthAtMost (fun g => IsCZGate g ∨ IsSGate g ∨ IsSdagGate g) 774 (dZ P) ∧
      ∀ s y, InCoset s y → P y = lift (s q) := by
  let G : Gate (Fin N × (tc (n + 2)).Qubit) → Prop := fun g => IsCZGate g ∨ IsSGate g ∨ IsSdagGate g
  let b := q.1
  let a := q.2
  have hGs : ∀ x, G ⟨{x}, dZ (fun y => lift (y x))⟩ := by
    intro x; right; left; exact ⟨x, by rw [sOp_eq_dZ]⟩
  have hGs1 : ∀ x, G ⟨{x}, dZ (fun y => 1 * lift (y x))⟩ := by
    intro x; simp only [one_mul]; exact hGs x
  have hGd : ∀ x, G ⟨{x}, dZ (fun y => 3 * lift (y x))⟩ := by
    intro x; right; right; exact ⟨x, by rw [sdagOp_eq_dZ]⟩
  have hGcz : ∀ x x', x ≠ x' → G ⟨{x, x'}, dZ (fun y => dbl (y x * y x'))⟩ := by
    intro x x' hne; left; refine ⟨x, x', hne, ?_⟩
    rw [czOp_eq_dZ]
    congr 1
    ext z; simp
  have c1 := single_circ G b a 0 0 diagP diagP_inj 1 hGs1
  have c2 := single_circ G b a 0 1 (fun t => diagP t + e 0) (add_e0_inj _ diagP_inj) 3 hGd
  have c3 := pair_circ G b a 0 0 ltPairs id swp Function.injective_id swp_inj hGs hGcz
  have c4 := pair_circ G b a 0 1 ltPairs (fun p => p + e 0) (fun p => swp p + e 0)
    (add_e0_inj _ Function.injective_id) (add_e0_inj _ swp_inj) hGs hGcz
  have h12 := hasDepth_mul G _ _ _ _ c1 c2
  have h123 := hasDepth_mul G _ _ _ _ h12 c3
  have h1234 := hasDepth_mul G _ _ _ _ h123 c4
  simp only [dZ_mul] at h1234
  refine ⟨_, h1234, ?_⟩
  intro s y hy
  obtain ⟨W, hW⟩ := hy b
  have hQ := lattice_S (n := n) a (fun α => s (b, α)) W
  rw [← hW] at hQ
  rw [show s q = s (b, a) from rfl, ← hQ]
  simp only [Pi.add_apply, id]
  unfold Qz
  simp only [pull_Ly, one_mul, Finset.sum_add_distrib]
  ring

lemma ph_circuit {Q : Type} [Fintype Q] (G : Gate Q → Prop) (x0 : Q)
    (hH : G ⟨{x0}, hOp x0⟩) (hS : G ⟨{x0}, sdagOp x0⟩) :
    HasDepthAtMost G 6 (ph8 • (1 : Op Q)) := by
  let gH : Gate Q := ⟨{x0}, hOp x0⟩
  let gS : Gate Q := ⟨{x0}, sdagOp x0⟩
  refine ⟨[[gH], [gS], [gH], [gS], [gH], [gS]], ?_, by simp, ?_⟩
  · intro L hL
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨fun g hg => by
        simp only [List.mem_singleton] at hg; subst hg; assumption, List.pairwise_singleton _ _⟩
  · simp only [circuitOp, layerOp, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.singleton_append, gH, gS]
    rw [show hOp x0 = lop x0 Hm2 from rfl, show sdagOp x0 = lop x0 Sd2 from sdagOp_lop x0]
    rw [lop_mul, lop_mul, lop_mul, lop_mul, lop_mul]
    rw [show Sd2 * (Hm2 * (Sd2 * (Hm2 * (Sd2 * Hm2)))) = Sd2 * Hm2 * Sd2 * Hm2 * Sd2 * Hm2 by
      simp only [Matrix.mul_assoc]]
    rw [sdagH_cube, smul_one_lop]

lemma tauE_symm {N : ℕ} (x : Fin N × (tc (n + 2)).Qubit) : (tauE N).symm x = tauE N x := by
  rw [Equiv.symm_apply_eq, tauE_tauE]

lemma hall_rlb {N : ℕ} (ψ : State (Fin N × (tc (n + 2)).Qubit)) (v : Cfg (Fin N × (tc (n + 2)).Qubit)) :
    (Hall *ᵥ (fun z => ψ (z ∘ tauE N))) v = (Hall *ᵥ ψ) (v ∘ tauE N) := by
  show ∑ y, (Hall : Op (Fin N × (tc (n + 2)).Qubit)) v y * ψ (y ∘ tauE N) =
    ∑ y, (Hall : Op (Fin N × (tc (n + 2)).Qubit)) (v ∘ tauE N) y * ψ y
  have hH : ∀ y, (Hall : Op (Fin N × (tc (n + 2)).Qubit)) v y =
      (Hall : Op (Fin N × (tc (n + 2)).Qubit)) (v ∘ tauE N) (y ∘ tauE N) := by
    intro y
    rw [Hall_apply, Hall_apply]
    rw [← Equiv.prod_comp (tauE N)]
    apply Finset.prod_congr rfl; intro x _
    simp [tauE_tauE]
  simp only [hH]
  exact Equiv.sum_comp (cfgEquiv (tauE N))
    (fun y => (Hall : Op (Fin N × (tc (n + 2)).Qubit)) (v ∘ tauE N) y * ψ y)

lemma mulVec_mul3 {Q : Type} [Fintype Q] (A B C : Op Q) (ψ : State Q) :
    (A * (B * C)) *ᵥ ψ = A *ᵥ (B *ᵥ (C *ᵥ ψ)) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

def G1c {N : ℕ} (w u : Cfg (Fin N × Fin 2)) : ℂ :=
  (2 : ℂ)⁻¹ ^ N * sgn2 (∑ r, u r * w (r.1, 1 - r.2))

theorem main_w (n N : ℕ) (q0 : Fin N × Fin 2) :
    ∃ U : Op (Fin N × (tc (n + 2)).Qubit),
      HasDepthAtMost (fun g => IsCZGate g ∨ IsSGate g ∨ IsSdagGate g ∨ IsHGate g) 776 U ∧
      Implements (blockLogState (tc (n + 2)) (tcXrep (n + 2)) N) U
        (Matrix.of fun w s => ∑ u, G1c w u * iPow4 (lift (u q0)) * G1c u s) := by
  obtain ⟨P, hPd, hP⟩ := main_sP n N q0
  let G' : Gate (Fin N × (tc (n + 2)).Qubit) → Prop :=
    fun g => IsCZGate g ∨ IsSGate g ∨ IsSdagGate g ∨ IsHGate g
  have hD : HasDepthAtMost G' 774 (dZ (fun z => P (z ∘ tauE N))) := by
    rw [← rlb_dZ]
    apply hasDepth_weaken (fun g => IsCZGate g ∨ IsSGate g ∨ IsSdagGate g) G'
    · rintro g (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    exact hasDepth_rlb (tauE N) _ (rlb_gateS (tauE N) _ rfl) 774 _ hPd
  have hHd : HasDepthAtMost G' 1 (Hall : Op (Fin N × (tc (n + 2)).Qubit)) :=
    Hall_depth G' (fun x => Or.inr (Or.inr (Or.inr ⟨x, rfl⟩)))
  have h1 := hasDepth_mul G' 1 774 _ _ hHd hD
  have h2 := hasDepth_mul G' 775 1 _ _ h1 hHd
  refine ⟨_, h2, ?_⟩
  intro s
  set st := blockLogState (tc (n + 2)) (tcXrep (n + 2)) N
  let st' : Cfg (Fin N × Fin 2) → State (Fin N × (tc (n + 2)).Qubit) := fun u v => st u (v ∘ tauE N)
  have e1 : Hall *ᵥ st s = ∑ u, G1c u s • st' u := by
    funext v
    rw [hall_bls]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, G1c, st']
    rfl
  have e2 : ∀ u, dZ (fun z => P (z ∘ tauE N)) *ᵥ st' u = iPow4 (lift (u q0)) • st' u := by
    intro u
    funext v
    simp only [dZ, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, st']
    by_cases h : InCoset u (v ∘ tauE N)
    · rw [hP u _ h]
    · rw [show st u (v ∘ tauE N) = 0 by simp only [st]; rw [bls_eq, if_neg h]]; simp
  have e3 : ∀ u, Hall *ᵥ st' u = ∑ w, G1c w u • st w := by
    intro u
    funext v
    rw [show st' u = fun z => st u (z ∘ tauE N) from rfl, hall_rlb, hall_bls]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, G1c]
    apply Finset.sum_congr rfl; intro w _
    congr 2
    funext x; simp [tauE_tauE]
  have hc : (Hall : Op (Fin N × (tc (n + 2)).Qubit)) *ᵥ ((dZ fun z => P (z ∘ tauE N)) *ᵥ (Hall *ᵥ st s)) =
      ∑ w, (∑ u, G1c w u * iPow4 (lift (u q0)) * G1c u s) • st w := by
    rw [e1, Matrix.mulVec_sum, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, e2, e3, Finset.smul_sum, smul_smul, Matrix.mulVec_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    rw [← Finset.sum_smul]
    congr 1
    apply Finset.sum_congr rfl; intro u _; ring
  rw [mulVec_mul3]
  convert hc with w
  simp only [Matrix.of_apply]

lemma entry_formula {L : Type} [Fintype L] (q : L) (M : Op L) (c : ℂ) (t s : Cfg L) :
    ((c • (1 : Op L)) * (sOp q * (M * sOp q))) t s =
      c * ((if t q = 0 then 1 else Complex.I) * M t s * (if s q = 0 then 1 else Complex.I)) := by
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
  unfold sOp
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

def rbar {N : ℕ} (r : Fin N × Fin 2) : Fin N × Fin 2 := (r.1, 1 - r.2)

lemma rbar_rbar {N : ℕ} (r : Fin N × Fin 2) : rbar (rbar r) = r := by
  simp [rbar, one_sub_fin2]

def rbarE (N : ℕ) : (Fin N × Fin 2) ≃ (Fin N × Fin 2) := ⟨rbar, rbar, rbar_rbar, rbar_rbar⟩

lemma sum_G1 {N : ℕ} (hN : 1 ≤ N) (q : Fin N × Fin 2) (t s : Cfg (Fin N × Fin 2)) :
    ∑ u, G1c t u * iPow4 (lift (u (rbar q))) * G1c u s =
      if (∀ r, r ≠ q → t r = s r) then (2 : ℂ)⁻¹ * (1 + sgn2 (t q + s q) * Complex.I) else 0 := by
  let D : Cfg (Fin N × Fin 2) := fun r => t (rbar r) + s (rbar r)
  have hprod : ∀ u : Cfg (Fin N × Fin 2), G1c t u * iPow4 (lift (u (rbar q))) * G1c u s =
      ((2 : ℂ)⁻¹ ^ N * (2 : ℂ)⁻¹ ^ N) * ∏ r, (sgn2 (u r * D r) *
        (if r = rbar q then iPow4 (lift (u r)) else 1)) := by
    intro u
    unfold G1c
    have hre : ∑ r, s r * u (r.1, 1 - r.2) = ∑ r, u r * s (rbar r) := by
      rw [← Equiv.sum_comp (rbarE N)]
      apply Finset.sum_congr rfl; intro r _
      simp only [rbarE, Equiv.coe_fn_mk]
      rw [show ((rbar r).1, 1 - (rbar r).2) = r from rbar_rbar r]; ring
    rw [hre, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ (rbar q)]
    rw [if_pos (Finset.mem_univ _), ← sgn2_sum]
    have hs : ∑ r, u r * t (r.1, 1 - r.2) = ∑ r, u r * t (rbar r) := rfl
    rw [hs]
    have h3 : sgn2 (∑ r, u r * D r) = sgn2 (∑ r, u r * t (rbar r)) * sgn2 (∑ r, u r * s (rbar r)) := by
      rw [← sgn2_add, ← Finset.sum_add_distrib]; congr 1
      apply Finset.sum_congr rfl; intro r _; simp only [D]; ring
    rw [h3]; ring
  simp only [hprod, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun r x => sgn2 (x * D r) * (if r = rbar q then iPow4 (lift x) else 1))]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (rbar q))]
  have hsum : ∀ r, ∑ x : ZMod 2, sgn2 (x * D r) * (if r = rbar q then iPow4 (lift x) else 1) =
      if r = rbar q then 1 + sgn2 (D r) * Complex.I else (if D r = 0 then 2 else 0) := by
    intro r
    rw [univ_zmod2, Finset.sum_pair (by decide)]
    by_cases hr : r = rbar q
    · simp only [hr, if_true, zero_mul, one_mul, lift_zero, lift_one, iPow4_zero, iPow4_one]
      simp [sgn2]
    · simp only [hr, if_false, zero_mul, one_mul, mul_one]
      rcases zmod2_cases (D r) with h | h <;> rw [h] <;> simp [sgn2] <;> norm_num
  have hD : D (rbar q) = t q + s q := by simp only [D, rbar_rbar]
  rw [hsum (rbar q), if_pos rfl, hD]
  rw [Finset.prod_congr rfl (fun r hr => by rw [hsum r, if_neg (Finset.ne_of_mem_erase hr)])]
  rw [Finset.prod_ite_zero, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]
  have hcond : (∀ r ∈ Finset.univ.erase (rbar q), D r = 0) ↔ (∀ r, r ≠ q → t r = s r) := by
    constructor
    · intro h r hr
      have := h (rbar r) (Finset.mem_erase.mpr ⟨fun h' => hr (by rw [← rbar_rbar r, h', rbar_rbar]),
        Finset.mem_univ _⟩)
      simp only [D, rbar_rbar] at this
      exact eq_of_add_zero' _ _ this
    · intro h r hr
      have hr' : rbar r ≠ q := fun h' => (Finset.ne_of_mem_erase hr) (by rw [← h', rbar_rbar])
      simp only [D]; rw [h _ hr', zmod2_add_self]
  by_cases hc : ∀ r, r ≠ q → t r = s r
  · rw [if_pos (hcond.mpr hc), if_pos hc]
    have hK1 : N + N = (Fintype.card (Fin N × Fin 2) - 1) + 1 := by
      simp [Fintype.card_prod]; omega
    have h2 : ((2 : ℂ)⁻¹ ^ N * (2 : ℂ)⁻¹ ^ N) * (2 : ℂ) ^ (Fintype.card (Fin N × Fin 2) - 1) = (2 : ℂ)⁻¹ := by
      rw [← pow_add, hK1, pow_succ, mul_comm ((2 : ℂ)⁻¹ ^ (Fintype.card (Fin N × Fin 2) - 1)), mul_assoc,
        ← mul_pow, inv_mul_cancel₀ (two_ne_zero), one_pow, mul_one]
    linear_combination (1 + sgn2 (t q + s q) * Complex.I) * h2
  · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]; ring

lemma logical_entry {N : ℕ} (hN : 1 ≤ N) (q : Fin N × Fin 2) (t s : Cfg (Fin N × Fin 2)) :
    ph8 * ((if t q = 0 then 1 else Complex.I) *
      (∑ u, G1c t u * iPow4 (lift (u (rbar q))) * G1c u s) *
      (if s q = 0 then 1 else Complex.I)) = hOp q t s := by
  rw [sum_G1 hN q t s]
  simp only [hOp, Matrix.of_apply]
  by_cases hc : ∀ r, r ≠ q → t r = s r
  · rw [if_pos hc, if_pos hc]
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    rcases zmod2_cases (t q) with h1 | h1 <;> rcases zmod2_cases (s q) with h2 | h2 <;>
      rw [h1, h2] <;> simp [sgn2, ph8, show (1 + 1 : ZMod 2) = 0 from rfl] <;> ring_nf <;>
      simp only [Complex.I_sq, hI3, Complex.I_pow_four] <;> ring_nf
  · rw [if_neg hc, if_neg hc]; ring

lemma impl_scalar {Q L : Type} [Fintype Q] [Fintype L] (st : Cfg L → State Q) (c : ℂ) :
    Implements st (c • (1 : Op Q)) (c • (1 : Op L)) := by
  intro s
  funext x
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_apply, Pi.smul_apply, Finset.sum_ite_eq']

theorem main_h (n N : ℕ) (hN : 1 ≤ N) (q : Fin N × Fin 2) :
    ∃ U : Op (Fin N × (tc (n + 2)).Qubit),
      HasDepthAtMost (fun g => IsCZGate g ∨ IsSGate g ∨ IsSdagGate g ∨ IsHGate g) 2330 U ∧
      Implements (blockLogState (tc (n + 2)) (tcXrep (n + 2)) N) U (hOp q) := by
  let G' : Gate (Fin N × (tc (n + 2)).Qubit) → Prop :=
    fun g => IsCZGate g ∨ IsSGate g ∨ IsSdagGate g ∨ IsHGate g
  obtain ⟨Uw, hUwd, hUw⟩ := main_w n N (rbar q)
  obtain ⟨Us, hUsd, hUs⟩ := main_s n N q
  have hUsd' : HasDepthAtMost G' 774 Us := by
    apply hasDepth_weaken (fun g => IsCZGate g ∨ IsSGate g ∨ IsSdagGate g) G'
    · rintro g (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    exact hUsd
  let x0 : Fin N × (tc (n + 2)).Qubit := (⟨0, hN⟩, qb 0 0)
  have hph := ph_circuit G' x0 (Or.inr (Or.inr (Or.inr ⟨x0, rfl⟩)))
    (Or.inr (Or.inr (Or.inl ⟨x0, rfl⟩)))
  have d1 := hasDepth_mul G' 774 776 _ _ hUsd' hUwd
  have d2 := hasDepth_mul G' (774 + 776) 774 _ _ d1 hUsd'
  have d3 := hasDepth_mul G' (774 + 776 + 774) 6 _ _ d2 hph
  refine ⟨_, d3, ?_⟩
  have i1 := implements_mul _ _ _ _ _ hUs hUw
  have i2 := implements_mul _ _ _ _ _ i1 hUs
  have i3 := implements_mul _ _ _ _ _ i2 (impl_scalar (blockLogState (tc (n + 2)) (tcXrep (n + 2)) N) ph8)
  intro s
  rw [i3 s]
  apply Finset.sum_congr rfl; intro t _
  rw [entry_formula, Matrix.of_apply, logical_entry hN q t s]

end W92

open ChainMapHierarchy
open BasedComplex

theorem solution (N : ℕ) (hN : 1 ≤ N) :
    ∃ D : ℕ, ∀ d ≥ 2,
      (∀ q : Fin N × Fin 2, ∃ U : Op (Fin N × (tc d).Qubit),
        HasDepthAtMost (fun g => IsCZGate g ∨ IsSGate g ∨ IsSdagGate g) D U ∧
          Implements (blockLogState (tc d) (tcXrep d) N) U (sOp q)) ∧
      (∀ q q' : Fin N × Fin 2, q ≠ q' → ∃ U : Op (Fin N × (tc d).Qubit),
        HasDepthAtMost (fun g => IsCZGate g ∨ IsZGate g) D U ∧
          Implements (blockLogState (tc d) (tcXrep d) N) U (czOp q q')) ∧
      (∀ q q' : Fin N × Fin 2, q ≠ q' → ∃ U : Op (Fin N × (tc d).Qubit),
        HasDepthAtMost IsCNOTGate D U ∧
          Implements (blockLogState (tc d) (tcXrep d) N) U (cnotOp q q')) ∧
      (∀ q : Fin N × Fin 2, ∃ U : Op (Fin N × (tc d).Qubit),
        HasDepthAtMost (fun g => IsCZGate g ∨ IsSGate g ∨ IsSdagGate g ∨ IsHGate g) D U ∧
          Implements (blockLogState (tc d) (tcXrep d) N) U (hOp q)) := by
  refine ⟨2330, ?_⟩
  intro d hd
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q
    obtain ⟨U, hU, hI⟩ := W92.main_s n N q
    exact ⟨U, W92.hasDepth_mono _ _ _ _ hU (by norm_num), hI⟩
  · intro q q' _
    obtain ⟨U, hU, hI⟩ := W92.main_cz n N q q'
    exact ⟨U, W92.hasDepth_mono _ _ _ _ hU (by norm_num), hI⟩
  · intro q q' hqq
    obtain ⟨U, hU, hI⟩ := W92.main_cnot n N q q' hqq
    exact ⟨U, W92.hasDepth_mono _ _ _ _ hU (by norm_num), hI⟩
  · intro q
    exact W92.main_h n N hN q
