-- Prove2me | solution 1 for ShortPathDequant.corollary_4_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:50:15.554518+00:00
-- url     : https://prove2.me/submissions/f6b23a54-49cc-476d-8a5f-c075c032d584

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_03.hex_d0.Def_ShortPathDequant_CSP
import Theorems.hex_77.hex_be.Thm_ShortPathDequant_theorem_C_1
import Theorems.hex_bd.hex_6c.Thm_ShortPathDequant_proposition_3_4
import Theorems.hex_2a.hex_f3.Thm_ShortPathDequant_lemma_5_4
import Theorems.hex_fa.hex_91.Thm_ShortPathDequant_lemma_5_6

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

open ShortPathDequant
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
open Filter Topology

namespace T35

variable {n k : ℕ}

/-- The number of local assignments of a constraint. -/
lemma card_local (I : WCSP n k) (j : Fin I.m) :
    Fintype.card ((I.vars j) → Bool) = 2 ^ I.arity j := by
  simp [WCSP.arity]

/-- `s_j < 2^{k_j}`. -/
lemma numSat_lt (I : WCSP n k) (j : Fin I.m) : I.numSat j < 2 ^ I.arity j := by
  rw [← card_local I j]
  unfold WCSP.numSat
  obtain ⟨a, ha⟩ := (I.nontrivial j).2
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
  have := h (Finset.mem_univ a)
  rw [Finset.mem_filter] at this
  rw [this.2] at ha
  exact Bool.noConfusion ha

/-- Summing a function of the local assignment over the cube. -/
lemma sum_local (I : WCSP n k) (j : Fin I.m) (G : ((I.vars j) → Bool) → ℝ) :
    ∑ x : Cube n, G (I.localAssign x j)
      = (Fintype.card ({i // i ∉ I.vars j} → Bool) : ℝ) * ∑ a, G a := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ I.vars j) (fun _ => Bool)
  have h1 : ∑ x : Cube n, G (I.localAssign x j) = ∑ x : Cube n, G (e x).1 := rfl
  rw [h1, Equiv.sum_comp e (fun p => G p.1), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.mul_sum]

/-- Each centered contribution averages to zero over the cube. -/
lemma sum_C (I : WCSP n k) (j : Fin I.m) : ∑ x : Cube n, I.C j x = 0 := by
  classical
  have h := sum_local I j (fun a => if I.P j a = true then -(I.w j : ℝ)
    else (I.numSat j : ℝ) / (2 ^ I.arity j - I.numSat j) * I.w j)
  have hC : ∀ x, I.C j x = (fun a => if I.P j a = true then -(I.w j : ℝ)
      else (I.numSat j : ℝ) / (2 ^ I.arity j - I.numSat j) * I.w j) (I.localAssign x j) :=
    fun x => rfl
  simp_rw [hC]
  rw [h]
  have hs : (I.numSat j : ℝ) < 2 ^ I.arity j := by exact_mod_cast numSat_lt I j
  have hzero : ∑ a : (I.vars j) → Bool, (if I.P j a = true then -(I.w j : ℝ)
      else (I.numSat j : ℝ) / (2 ^ I.arity j - I.numSat j) * I.w j) = 0 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc1 : ((Finset.univ.filter fun a => I.P j a = true).card : ℝ) = I.numSat j := rfl
    have hc2 : ((Finset.univ.filter fun a => ¬ I.P j a = true).card : ℝ)
        = 2 ^ I.arity j - I.numSat j := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ((I.vars j) → Bool)))
        (fun a => I.P j a = true)
      rw [Finset.card_univ, card_local] at this
      have h' : ((Finset.univ.filter fun a => ¬ I.P j a = true).card : ℝ)
          = ((2 ^ I.arity j : ℕ) : ℝ) - ((Finset.univ.filter fun a => I.P j a = true).card : ℝ) := by
        rw [← this]
        push_cast
        ring
      rw [h', hc1]
      push_cast
      ring
    rw [hc1, hc2]
    have hne : (2 : ℝ) ^ I.arity j - I.numSat j ≠ 0 := by linarith
    field_simp
    ring
  rw [hzero, mul_zero]

/-- `H_min ≤ 0`: the centered objective averages to zero. -/
lemma Hmin_nonpos (I : WCSP n k) : Hmin I.H ≤ 0 := by
  have hsum : ∑ x : Cube n, I.H x = 0 := by
    unfold WCSP.H
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => sum_C I j
  have hle : ∑ _x : Cube n, Hmin I.H ≤ ∑ x : Cube n, I.H x :=
    Finset.sum_le_sum fun x _ => Finset.inf'_le _ (Finset.mem_univ x)
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
  have hpos : (0 : ℝ) < Fintype.card (Cube n) := by exact_mod_cast Fintype.card_pos
  nlinarith

lemma Lambda_nonneg (I : WCSP n k) (j : Fin I.m) : 0 ≤ I.Lambda j := by
  unfold WCSP.Lambda
  have hs : (I.numSat j : ℝ) < 2 ^ I.arity j := by exact_mod_cast numSat_lt I j
  apply div_nonneg (by positivity)
  linarith

lemma LambdaMax_nonneg (I : WCSP n k) : 0 ≤ I.LambdaMax :=
  Real.iSup_nonneg fun j => Lambda_nonneg I j

lemma deg_nonneg (I : WCSP n k) (i : Fin n) : 0 ≤ I.deg i :=
  Finset.sum_nonneg fun j _ => by exact_mod_cast (I.w_pos j).le

lemma Sigma_nonneg (I : WCSP n k) : 0 ≤ I.Sigma :=
  Finset.sum_nonneg fun i _ => deg_nonneg I i

lemma davg_nonneg (I : WCSP n k) : 0 ≤ I.davg :=
  div_nonneg (Sigma_nonneg I) (Nat.cast_nonneg n)

lemma theta_nonneg (I : WCSP n k) (η : ℝ) (hη : 0 ≤ η) : 0 ≤ I.theta η := by
  unfold WCSP.theta
  apply div_nonneg (mul_nonneg hη (abs_nonneg _))
  exact mul_nonneg (LambdaMax_nonneg I) (Sigma_nonneg I)

/-- The bit-flip map `y ↦ x ⊕ x' ⊕ y` exchanges the restricted balls centred at `x` and `x'`. -/
lemma card_restrictedBall_eq (L : Finset (Fin n)) (x x' : Cube n) (r : ℕ) :
    (restrictedBall L x r).card = (restrictedBall L x' r).card := by
  classical
  have key : ∀ (a b : Cube n) (y : Cube n) (l : Fin n),
      (b l ≠ xor (xor (b l) (a l)) (y l)) ↔ (a l ≠ y l) := by
    intro a b y l
    cases a l <;> cases b l <;> cases y l <;> simp
  have hmap : ∀ (a b : Cube n), ∀ y ∈ restrictedBall L a r,
      (fun i => xor (xor (b i) (a i)) (y i)) ∈ restrictedBall L b r := by
    intro a b y hy
    simp only [restrictedBall, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨fun l hl => hy1 l ((key a b y l).mp hl), ?_⟩
    have : hammingDist b (fun i => xor (xor (b i) (a i)) (y i)) = hammingDist a y := by
      unfold hammingDist
      congr 1
      exact Finset.filter_congr fun l _ => key a b y l
    rw [this]
    exact hy2
  have hinv : ∀ (a b : Cube n) (y : Cube n),
      (fun i => xor (xor (a i) (b i)) ((fun i => xor (xor (b i) (a i)) (y i)) i)) = y := by
    intro a b y
    funext l
    show xor (xor (a l) (b l)) (xor (xor (b l) (a l)) (y l)) = y l
    cases a l <;> cases b l <;> cases y l <;> rfl
  exact Finset.card_nbij' (fun y => fun i => xor (xor (x' i) (x i)) (y i))
    (fun y => fun i => xor (xor (x i) (x' i)) (y i))
    (fun y hy => hmap x x' y hy) (fun y hy => hmap x' x y hy)
    (fun y _ => hinv x x' y) (fun y _ => hinv x' x y)

/-- A restricted ball contains the flips of `x` on every `r₀`-subset of `L`, `r₀ ≤ r`. -/
lemma choose_le_card_restrictedBall (L : Finset (Fin n)) (x : Cube n) (r r₀ : ℕ)
    (hr : r₀ ≤ r) : L.card.choose r₀ ≤ (restrictedBall L x r).card := by
  classical
  rw [← Finset.card_powersetCard]
  let f : Finset (Fin n) → Cube n := fun A i => if i ∈ A then !(x i) else x i
  have hdiff : ∀ A i, x i ≠ f A i ↔ i ∈ A := by
    intro A i
    simp only [f]
    split_ifs with h <;> simp [h]
  apply Finset.card_le_card_of_injOn f
  · intro A hA
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hA
    simp only [Finset.coe_filter, restrictedBall, Set.mem_setOf_eq, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_coe]
    refine ⟨fun i hi => hA.1 ((hdiff A i).mp hi), ?_⟩
    have : hammingDist x (f A) = A.card := by
      unfold hammingDist
      congr 1
      ext i
      simp [hdiff A i]
    rw [this, hA.2]
    exact hr
  · intro A _ B _ hAB
    ext i
    rw [← hdiff A i, ← hdiff B i, hAB]

end T35

namespace McD

/-- The uniform average over the Boolean cube. -/
noncomputable def avg {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ := (∑ x, f x) / 2 ^ n

/-- Sums over `Fin (n+1) → Bool` split along the first coordinate. -/
lemma sum_split {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, F x = ∑ b : Bool, ∑ y : Fin n → Bool, F (Fin.cons b y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The moment generating function bound behind McDiarmid's inequality, for the uniform
distribution on the cube. -/
lemma mgf_bound : ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ) (c : Fin n → ℝ),
    (∀ x i b, |f x - f (Function.update x i b)| ≤ c i) → ∀ l : ℝ,
    ∑ x, Real.exp (l * (f x - avg f)) ≤ 2 ^ n * Real.exp (l ^ 2 * (∑ i, c i ^ 2) / 8)
  | 0, f, c, _, l => by
      simp [avg]
  | n + 1, f, c, hf, l => by
      set fb : Bool → (Fin n → Bool) → ℝ := fun b y => f (Fin.cons b y) with hfb
      have hfb_bd : ∀ b, ∀ y i b', |fb b y - fb b (Function.update y i b')| ≤ c i.succ := by
        intro b y i b'
        simp only [hfb]
        rw [Fin.cons_update]
        exact hf _ _ _
      set g : Bool → ℝ := fun b => avg (fb b) with hg
      have h2n : (0 : ℝ) < 2 ^ n := by positivity
      have havg : avg f = (g true + g false) / 2 := by
        simp only [avg, hg, hfb]
        rw [sum_split, Fintype.sum_bool]
        field_simp
        ring
      -- the first-coordinate fluctuation
      set d := g true - g false with hd
      have hd_le : |d| ≤ c 0 := by
        have hsum : d = (∑ y : Fin n → Bool, (f (Fin.cons true y) - f (Fin.cons false y))) / 2 ^ n := by
          simp only [hd, hg, avg, hfb]
          rw [Finset.sum_sub_distrib]
          ring
        rw [hsum, abs_div, abs_of_pos h2n, div_le_iff₀ h2n]
        calc |∑ y : Fin n → Bool, (f (Fin.cons true y) - f (Fin.cons false y))|
            ≤ ∑ y : Fin n → Bool, |f (Fin.cons true y) - f (Fin.cons false y)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _y : Fin n → Bool, c 0 := by
              apply Finset.sum_le_sum
              intro y _
              have := hf (Fin.cons false y) 0 true
              rw [Fin.update_cons_zero, abs_sub_comm] at this
              exact this
          _ = c 0 * 2 ^ n := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              simp [mul_comm]
      have hc0 : 0 ≤ c 0 := le_trans (abs_nonneg _) hd_le
      have hd2 : d ^ 2 ≤ c 0 ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hd_le 2
      -- induction hypothesis for each slice
      have hIH := fun b => mgf_bound n (fb b) (fun i => c i.succ) (hfb_bd b) l
      set S' := ∑ i : Fin n, c i.succ ^ 2 with hS'
      have hstep : ∀ b : Bool, ∑ y : Fin n → Bool, Real.exp (l * (fb b y - avg f))
          = Real.exp (l * (g b - avg f)) * ∑ y : Fin n → Bool, Real.exp (l * (fb b y - g b)) := by
        intro b
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Real.exp_add]
        congr 1
        ring
      rw [sum_split]
      calc ∑ b : Bool, ∑ y : Fin n → Bool, Real.exp (l * (f (Fin.cons b y) - avg f))
          = ∑ b : Bool, Real.exp (l * (g b - avg f)) *
              ∑ y : Fin n → Bool, Real.exp (l * (fb b y - g b)) :=
            Finset.sum_congr rfl fun b _ => hstep b
        _ ≤ ∑ b : Bool, Real.exp (l * (g b - avg f)) *
              (2 ^ n * Real.exp (l ^ 2 * S' / 8)) := by
            apply Finset.sum_le_sum
            intro b _
            exact mul_le_mul_of_nonneg_left (hIH b) (Real.exp_pos _).le
        _ = (Real.exp (l * (d / 2)) + Real.exp (-(l * (d / 2)))) *
              (2 ^ n * Real.exp (l ^ 2 * S' / 8)) := by
            rw [← Finset.sum_mul, Fintype.sum_bool, havg]
            congr 3
            · simp only [hd]; ring
            · simp only [hd]; ring
        _ ≤ (2 * Real.exp ((l * (d / 2)) ^ 2 / 2)) * (2 ^ n * Real.exp (l ^ 2 * S' / 8)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have := Real.cosh_le_exp_half_sq (l * (d / 2))
            rw [Real.cosh_eq] at this
            linarith
        _ ≤ (2 * Real.exp (l ^ 2 * c 0 ^ 2 / 8)) * (2 ^ n * Real.exp (l ^ 2 * S' / 8)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply Real.exp_le_exp.mpr
            have : (l * (d / 2)) ^ 2 / 2 = l ^ 2 * d ^ 2 / 8 := by ring
            rw [this]
            have hl2 : 0 ≤ l ^ 2 := sq_nonneg l
            nlinarith
        _ = 2 ^ (n + 1) * Real.exp (l ^ 2 * (∑ i, c i ^ 2) / 8) := by
            rw [Fin.sum_univ_succ]
            have e1 : l ^ 2 * (c 0 ^ 2 + ∑ i : Fin n, c i.succ ^ 2) / 8
                = l ^ 2 * c 0 ^ 2 / 8 + l ^ 2 * S' / 8 := by
              rw [hS']
              ring
            rw [e1, Real.exp_add, pow_succ (2 : ℝ) n]
            ring

/-- McDiarmid's inequality (lower tail) for the uniform distribution on the cube. -/
lemma lower_tail {n : ℕ} (f : (Fin n → Bool) → ℝ) (c : Fin n → ℝ)
    (hf : ∀ x i b, |f x - f (Function.update x i b)| ≤ c i) (t : ℝ) (ht : 0 ≤ t)
    (hS : 0 < ∑ i, c i ^ 2) :
    ((Finset.univ.filter fun x => f x - avg f ≤ -t).card : ℝ)
      ≤ 2 ^ n * Real.exp (-(2 * t ^ 2 / ∑ i, c i ^ 2)) := by
  classical
  set S := ∑ i, c i ^ 2 with hSdef
  set l := 4 * t / S with hl
  have hl0 : 0 ≤ l := by positivity
  have hmgf := mgf_bound n f c hf (-l)
  have h1 : ((Finset.univ.filter fun x => f x - avg f ≤ -t).card : ℝ) * Real.exp (l * t)
      ≤ ∑ x, Real.exp (-l * (f x - avg f)) := by
    calc ((Finset.univ.filter fun x => f x - avg f ≤ -t).card : ℝ) * Real.exp (l * t)
        = ∑ _x ∈ Finset.univ.filter (fun x => f x - avg f ≤ -t), Real.exp (l * t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x => f x - avg f ≤ -t),
            Real.exp (-l * (f x - avg f)) := by
          apply Finset.sum_le_sum
          intro x hx
          rw [Finset.mem_filter] at hx
          apply Real.exp_le_exp.mpr
          nlinarith [hx.2]
      _ ≤ ∑ x, Real.exp (-l * (f x - avg f)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => (Real.exp_pos _).le
  have h2 := h1.trans hmgf
  have hexp : (-l) ^ 2 * S / 8 - l * t = -(2 * t ^ 2 / S) := by
    rw [hl]
    field_simp
    ring
  rw [← le_div_iff₀ (Real.exp_pos _), mul_div_assoc, ← Real.exp_sub, hexp] at h2
  exact h2

end McD

namespace P44

variable {n k : ℕ}

lemma sum_H (I : WCSP n k) : ∑ x : Cube n, I.H x = 0 := by
  unfold WCSP.H
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => T35.sum_C I j

lemma localAssign_update_of_not_mem (I : WCSP n k) (j : Fin I.m) (x : Cube n) (i : Fin n)
    (b : Bool) (hi : i ∉ I.vars j) :
    I.localAssign (Function.update x i b) j = I.localAssign x j := by
  funext l
  simp only [WCSP.localAssign]
  rw [Function.update_of_ne]
  intro h
  exact hi (h ▸ l.2)

lemma C_diff (I : WCSP n k) (j : Fin I.m) (x x' : Cube n) :
    |I.C j x - I.C j x'| ≤ I.Lambda j * I.w j := by
  have hs : (I.numSat j : ℝ) < 2 ^ I.arity j := by exact_mod_cast T35.numSat_lt I j
  have hpos : (0 : ℝ) < 2 ^ I.arity j - I.numSat j := by linarith
  have hw : (0 : ℝ) < I.w j := by exact_mod_cast I.w_pos j
  have hΛw : I.Lambda j * I.w j
      = I.w j + (I.numSat j : ℝ) / (2 ^ I.arity j - I.numSat j) * I.w j := by
    unfold WCSP.Lambda
    field_simp
    ring
  have hnn : 0 ≤ (I.numSat j : ℝ) / (2 ^ I.arity j - I.numSat j) * I.w j := by positivity
  rw [hΛw]
  unfold WCSP.C
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma H_diff (I : WCSP n k) (x : Cube n) (i : Fin n) (b : Bool) :
    |I.H x - I.H (Function.update x i b)| ≤ I.LambdaMax * I.deg i := by
  classical
  unfold WCSP.H
  rw [← Finset.sum_sub_distrib]
  calc |∑ j, (I.C j x - I.C j (Function.update x i b))|
      ≤ ∑ j, |I.C j x - I.C j (Function.update x i b)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (if i ∈ I.vars j then I.LambdaMax * I.w j else 0) := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs with hij
        · exact (C_diff I j _ _).trans (mul_le_mul_of_nonneg_right
            (le_ciSup (Finite.bddAbove_range _) j) (by exact_mod_cast (I.w_pos j).le))
        · have : I.C j (Function.update x i b) = I.C j x := by
            unfold WCSP.C
            rw [localAssign_update_of_not_mem I j x i b hij]
          rw [this, sub_self, abs_zero]
    _ = I.LambdaMax * I.deg i := by
        rw [← Finset.sum_filter, WCSP.deg, Finset.mul_sum]

end P44

private lemma ball_card_le {n : ℕ} (x : Cube n) (r : ℕ) (hn : 0 < n) (hr1 : 1 ≤ r)
    (hrn : (r : ℝ) / n ≤ 1 / 2) :
    ((ball x r).card : ℝ) ≤ Real.exp (n * Real.binEntropy ((r : ℝ) / n)) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set p : ℝ := (r : ℝ) / n with hp
  have hp0 : 0 < p := div_pos (by exact_mod_cast (show 0 < r by omega)) hnR
  have hp1 : p ≤ 1 - p := by linarith
  have hrn' : r ≤ n := by
    have h1 : (r : ℝ) ≤ n / 2 := by
      have := (div_le_iff₀ hnR).mp hrn
      linarith
    exact_mod_cast (by linarith : (r : ℝ) ≤ n)
  -- the product weights `W y = p^{d(x,y)} (1-p)^{n-d(x,y)}` sum to one
  set W : Cube n → ℝ := fun y => ∏ i, (if x i = y i then 1 - p else p) with hW
  have hWsum : ∑ y : Cube n, W y = 1 := by
    rw [hW]
    simp only
    rw [(Fintype.prod_sum (fun i b => if x i = b then 1 - p else p)).symm]
    apply Finset.prod_eq_one
    intro i _
    rw [Fintype.sum_bool]
    cases x i <;> simp
  have hW0 : ∀ y, 0 ≤ W y := fun y =>
    Finset.prod_nonneg fun i _ => by split_ifs <;> linarith
  have hWd : ∀ y, W y = p ^ (hammingDist x y) * (1 - p) ^ (n - hammingDist x y) := by
    intro y
    rw [hW]
    simp only
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_comm]
    have h := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin n))) (fun i => x i = y i)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have hd : hammingDist x y = (univ.filter fun i => ¬ x i = y i).card := rfl
    rw [hd]
    congr 2
    omega
  have hWlow : ∀ y ∈ ball x r, p ^ r * (1 - p) ^ (n - r) ≤ W y := by
    intro y hy
    have hd : hammingDist x y ≤ r := (Finset.mem_filter.mp hy).2
    rw [hWd]
    have e1 : p ^ r = p ^ hammingDist x y * p ^ (r - hammingDist x y) := by
      rw [← pow_add]
      congr 1
      omega
    have e2 : (1 - p) ^ (n - hammingDist x y)
        = (1 - p) ^ (r - hammingDist x y) * (1 - p) ^ (n - r) := by
      rw [← pow_add]
      congr 1
      omega
    rw [e1, e2]
    have hle : p ^ (r - hammingDist x y) ≤ (1 - p) ^ (r - hammingDist x y) :=
      pow_le_pow_left₀ hp0.le hp1 _
    have hpd : 0 ≤ p ^ hammingDist x y := pow_nonneg hp0.le _
    have hq : 0 ≤ (1 - p) ^ (n - r) := pow_nonneg (by linarith) _
    calc p ^ hammingDist x y * p ^ (r - hammingDist x y) * (1 - p) ^ (n - r)
        ≤ p ^ hammingDist x y * (1 - p) ^ (r - hammingDist x y) * (1 - p) ^ (n - r) := by
          gcongr
      _ = p ^ hammingDist x y * ((1 - p) ^ (r - hammingDist x y) * (1 - p) ^ (n - r)) := by
          ring
  have hcount : ((ball x r).card : ℝ) * (p ^ r * (1 - p) ^ (n - r)) ≤ 1 := by
    calc ((ball x r).card : ℝ) * (p ^ r * (1 - p) ^ (n - r))
        = ∑ _y ∈ ball x r, p ^ r * (1 - p) ^ (n - r) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ ball x r, W y := Finset.sum_le_sum hWlow
      _ ≤ ∑ y : Cube n, W y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hW0 y
      _ = 1 := hWsum
  -- `p^r (1-p)^{n-r} = exp(-n H(p))` for `p = r/n`
  have hexp : p ^ r * (1 - p) ^ (n - r) = Real.exp (-(n * Real.binEntropy p)) := by
    have hp1' : 0 < 1 - p := by linarith
    have hr : (r : ℝ) = n * p := by rw [hp]; field_simp
    have hnr : ((n - r : ℕ) : ℝ) = n * (1 - p) := by rw [Nat.cast_sub hrn', hr]; ring
    have h1 : p ^ r = Real.exp (r * Real.log p) := by rw [Real.exp_nat_mul, Real.exp_log hp0]
    have h2 : (1 - p) ^ (n - r) = Real.exp (((n - r : ℕ) : ℝ) * Real.log (1 - p)) := by
      rw [Real.exp_nat_mul, Real.exp_log hp1']
    rw [h1, h2, ← Real.exp_add, Real.binEntropy, Real.log_inv, Real.log_inv, hr, hnr]
    congr 1
    ring
  rw [hexp] at hcount
  calc ((ball x r).card : ℝ)
      = (ball x r).card * Real.exp (-(n * Real.binEntropy p)) *
          Real.exp (n * Real.binEntropy p) := by
        rw [mul_assoc, ← Real.exp_add]
        simp
    _ ≤ 1 * Real.exp (n * Real.binEntropy p) := by gcongr
    _ = Real.exp (n * Real.binEntropy p) := one_mul _


namespace C2

variable {n k : ℕ}

lemma arity_pos (I : WCSP n k) (j : Fin I.m) : 1 ≤ I.arity j := by
  by_contra hcon
  push_neg at hcon
  have h0 : (I.vars j).card = 0 := by
    have : I.arity j = 0 := by omega
    exact this
  rw [Finset.card_eq_zero] at h0
  obtain ⟨a, ha⟩ := (I.nontrivial j).1
  obtain ⟨b, hb⟩ := (I.nontrivial j).2
  have hab : a = b := by
    funext i
    exfalso
    exact (Finset.eq_empty_iff_forall_notMem.mp h0) i.1 i.2
  rw [hab] at ha
  rw [ha] at hb
  exact Bool.noConfusion hb

lemma numSat_pos (I : WCSP n k) (j : Fin I.m) : 1 ≤ I.numSat j := by
  unfold WCSP.numSat
  obtain ⟨a, ha⟩ := (I.nontrivial j).1
  exact Finset.card_pos.mpr ⟨a, by simp [ha]⟩

lemma Lambda_mul_arity (I : WCSP n k) (j : Fin I.m) : 2 ≤ I.Lambda j * I.arity j := by
  unfold WCSP.Lambda
  have hs : (I.numSat j : ℝ) < 2 ^ I.arity j := by exact_mod_cast T35.numSat_lt I j
  have hs1 : (1 : ℝ) ≤ I.numSat j := by exact_mod_cast numSat_pos I j
  have hk1 := arity_pos I j
  have hden : 0 < (2 : ℝ) ^ I.arity j - I.numSat j := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  rcases Nat.lt_or_ge (I.arity j) 2 with hk | hk
  · have hk' : I.arity j = 1 := by omega
    rw [hk']
    norm_num
    linarith
  · have hk2 : (2 : ℝ) ≤ I.arity j := by exact_mod_cast hk
    have hP : (0 : ℝ) < 2 ^ I.arity j := by positivity
    nlinarith

lemma Lambda_le_max (I : WCSP n k) (j : Fin I.m) : I.Lambda j ≤ I.LambdaMax :=
  le_ciSup (Set.finite_range _).bddAbove j

lemma sigma_eq (I : WCSP n k) : I.Sigma = ∑ j, (I.arity j : ℝ) * I.w j := by
  classical
  unfold WCSP.Sigma WCSP.deg WCSP.arity
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hf : (Finset.univ.filter fun i => i ∈ I.vars j) = I.vars j := by
    ext i
    simp
  rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul]

lemma LSigma_ge (I : WCSP n k) : 2 * I.W ≤ I.LambdaMax * I.Sigma := by
  rw [sigma_eq, Finset.mul_sum, WCSP.W, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have h1 := Lambda_mul_arity I j
  have h2 := Lambda_le_max I j
  have hw : (0 : ℝ) < I.w j := by exact_mod_cast I.w_pos j
  have hk : (0 : ℝ) ≤ I.arity j := Nat.cast_nonneg _
  have h3 : I.Lambda j * I.arity j ≤ I.LambdaMax * I.arity j := mul_le_mul_of_nonneg_right h2 hk
  nlinarith

lemma Sigma_pos (I : WCSP n k) (hm : 0 < I.m) : 0 < I.Sigma := by
  rw [sigma_eq]
  apply Finset.sum_pos (fun j _ => mul_pos (by exact_mod_cast arity_pos I j)
    (by exact_mod_cast I.w_pos j)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩

lemma n_pos (I : WCSP n k) (hm : 0 < I.m) : 0 < n := by
  have h1 := arity_pos I ⟨0, hm⟩
  have h2 : (I.vars ⟨0, hm⟩).card ≤ n := by simpa using Finset.card_le_univ (I.vars ⟨0, hm⟩)
  unfold WCSP.arity at h1
  omega

lemma Lambda_ge_one (I : WCSP n k) (j : Fin I.m) : 1 ≤ I.Lambda j := by
  unfold WCSP.Lambda
  have hs : (I.numSat j : ℝ) < 2 ^ I.arity j := by exact_mod_cast T35.numSat_lt I j
  have hs0 : (0 : ℝ) ≤ I.numSat j := Nat.cast_nonneg _
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma LambdaMax_ge_one (I : WCSP n k) (hm : 0 < I.m) : 1 ≤ I.LambdaMax :=
  (Lambda_ge_one I ⟨0, hm⟩).trans (Lambda_le_max I _)

lemma D_ge_one (I : WCSP n k) (hm : 0 < I.m) : 1 ≤ I.D := by
  unfold WCSP.D
  have hS := Sigma_pos I hm
  rw [le_div_iff₀ (by positivity), one_mul]
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := I.deg)
  rw [Finset.card_univ, Fintype.card_fin] at h
  unfold WCSP.Sigma
  exact h

lemma W_nonneg (I : WCSP n k) : 0 ≤ I.W :=
  Finset.sum_nonneg fun j _ => by exact_mod_cast (I.w_pos j).le

/-- A crude entropy bound: `h(p) ≤ p (1 + ln (1/p)) / ln 2`. -/
lemma ent_crude (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    h p ≤ p * (1 + Real.log (1 / p)) / Real.log 2 := by
  unfold h
  apply div_le_div_of_nonneg_right _ (Real.log_pos one_lt_two).le
  unfold Real.binEntropy
  have h1 : Real.log (1 - p)⁻¹ ≤ (1 - p)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith))
  have h2 : (1 - p) * ((1 - p)⁻¹ - 1) = p := by
    have : 1 - p ≠ 0 := by linarith
    field_simp
    ring
  have h3 : (1 - p) * Real.log (1 - p)⁻¹ ≤ p :=
    calc (1 - p) * Real.log (1 - p)⁻¹ ≤ (1 - p) * ((1 - p)⁻¹ - 1) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = p := h2
  rw [one_div]
  nlinarith

lemma h_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) : h a ≤ h b := by
  unfold h
  apply div_le_div_of_nonneg_right _ (Real.log_pos one_lt_two).le
  exact Real.binEntropy_strictMonoOn.monotoneOn ⟨ha, by linarith⟩ ⟨by linarith, by linarith⟩ hab

/-- The entropy inequality behind the volume bound of the searched balls. -/
lemma ent_ineq (η θ : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (hθ0 : 0 ≤ θ) (hθη : θ ≤ η / 2) :
    h (θ / 2) + min (h θ / 2) (2 * (1 - η) ^ 2 * θ ^ 2 / (η ^ 2 * Real.log 2)) ≤ 1 := by
  have hl2 := Real.log_two_gt_d9
  have hl2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set u := 1 / Real.log 2 with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 3 / 2 := by
    rw [hu, div_le_iff₀ hl2pos]
    norm_num at hl2 ⊢
    linarith
  have h18 : h (1 / 8) ≤ u / 8 + 3 / 8 := by
    have := ent_crude (1 / 8) (by norm_num) (by norm_num)
    rw [show Real.log (1 / (1 / 8)) = 3 * Real.log 2 by
      rw [show (1 : ℝ) / (1 / 8) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast
      ring] at this
    calc h (1 / 8) ≤ 1 / 8 * (1 + 3 * Real.log 2) / Real.log 2 := this
      _ = u / 8 + 3 / 8 := by
          rw [hu]
          field_simp
  have h14 : h (1 / 4) ≤ u / 4 + 1 / 2 := by
    have := ent_crude (1 / 4) (by norm_num) (by norm_num)
    rw [show Real.log (1 / (1 / 4)) = 2 * Real.log 2 by
      rw [show (1 : ℝ) / (1 / 4) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring] at this
    calc h (1 / 4) ≤ 1 / 4 * (1 + 2 * Real.log 2) / Real.log 2 := this
      _ = u / 4 + 1 / 2 := by
          rw [hu]
          field_simp
          ring
  have h316 : h (3 / 16) ≤ 3 / 4 := by
    have := ent_crude (3 / 16) (by norm_num) (by norm_num)
    have hl3 : 1 ≤ Real.log 3 := by
      rw [← Real.log_exp 1]
      apply Real.log_le_log (Real.exp_pos 1)
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith
    have e : Real.log (1 / (3 / 16)) = 4 * Real.log 2 - Real.log 3 := by
      rw [show (1 : ℝ) / (3 / 16) = 2 ^ 4 / 3 by norm_num, Real.log_div (by norm_num) (by norm_num),
        Real.log_pow]
      push_cast
      ring
    rw [e] at this
    calc h (3 / 16) ≤ 3 / 16 * (1 + (4 * Real.log 2 - Real.log 3)) / Real.log 2 := this
      _ ≤ 3 / 16 * (4 * Real.log 2) / Real.log 2 := by gcongr; linarith
      _ = 3 / 4 := by field_simp; ring
  set B := 2 * (1 - η) ^ 2 * θ ^ 2 / (η ^ 2 * Real.log 2) with hB
  have hBb : 0 < θ → B ≤ (1 - 2 * θ) ^ 2 * u / 2 := by
    intro hθ
    have key : 2 * θ * (1 - η) ≤ η * (1 - 2 * θ) := by nlinarith
    have hlhs : 0 ≤ 2 * θ * (1 - η) := by nlinarith
    have hsq : (2 * θ * (1 - η)) ^ 2 ≤ (η * (1 - 2 * θ)) ^ 2 := pow_le_pow_left₀ hlhs key 2
    rw [hB, hu, div_le_iff₀ (by positivity)]
    have : (1 - 2 * θ) ^ 2 * (1 / Real.log 2) / 2 * (η ^ 2 * Real.log 2)
        = η ^ 2 * (1 - 2 * θ) ^ 2 / 2 := by
      field_simp
    rw [this]
    nlinarith
  rcases le_or_gt θ (1 / 4) with hθ1 | hθ1
  · have e1 : h (θ / 2) ≤ h (1 / 8) := h_mono (by positivity) (by linarith) (by norm_num)
    have e2 : h θ ≤ h (1 / 4) := h_mono hθ0 hθ1 (by norm_num)
    have : min (h θ / 2) B ≤ h θ / 2 := min_le_left _ _
    linarith
  · have hθpos : 0 < θ := by linarith
    have hB' := hBb hθpos
    have hθ12 : θ < 1 / 2 := by linarith
    have : min (h θ / 2) B ≤ B := min_le_right _ _
    rcases le_or_gt θ (3 / 8) with hθ2 | hθ2
    · have e1 : h (θ / 2) ≤ h (3 / 16) := h_mono (by positivity) (by linarith) (by norm_num)
      have e3 : (1 - 2 * θ) ^ 2 ≤ 1 / 4 := by nlinarith
      have e4 : (1 - 2 * θ) ^ 2 * u / 2 ≤ 1 / 4 * u / 2 := by gcongr
      nlinarith
    · have e1 : h (θ / 2) ≤ h (1 / 4) := h_mono (by positivity) (by linarith) (by norm_num)
      have e3 : (1 - 2 * θ) ^ 2 ≤ 1 / 16 := by nlinarith
      have e4 : (1 - 2 * θ) ^ 2 * u / 2 ≤ 1 / 16 * u / 2 := by gcongr
      nlinarith

end C2

namespace C2

variable {n k : ℕ}

/-- McDiarmid: few assignments have energy at most `(1 − η) U`. -/
lemma tail_card (I : WCSP n k) (hm : 0 < I.m) (η U : ℝ) (hη1 : η < 1) (hU : U < 0) :
    ((Finset.univ.filter fun x => I.H x ≤ (1 - η) * U).card : ℝ) ≤ I.Tmax η U := by
  classical
  unfold WCSP.Tmax
  have hΛ : I.LambdaMax ≠ 0 := by linarith [LambdaMax_ge_one I hm]
  have hD : I.D ≠ 0 := by linarith [D_ge_one I hm]
  have hSig : I.Sigma ≠ 0 := (Sigma_pos I hm).ne'
  have hn : (n : ℝ) ≠ 0 := by
    have := n_pos I hm
    positivity
  have hsd : ∑ i, I.deg i ^ 2 ≠ 0 := by
    intro h
    apply hD
    simp [WCSP.D, h]
  have hsd0 : 0 < ∑ i, I.deg i ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hsd)
  set c : Fin n → ℝ := fun i => I.LambdaMax * I.deg i with hc
  have hS : ∑ i, c i ^ 2 = I.LambdaMax ^ 2 * ∑ i, I.deg i ^ 2 := by
    rw [hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hS0 : 0 < ∑ i, c i ^ 2 := by
    rw [hS]
    have : 0 < I.LambdaMax ^ 2 := by positivity
    positivity
  set t := (1 - η) * |U| with ht
  have ht0 : 0 ≤ t := mul_nonneg (by linarith) (abs_nonneg _)
  have htail := McD.lower_tail I.H c (fun x i b => P44.H_diff I x i b) t ht0 hS0
  have havg : McD.avg I.H = 0 := by
    simp [McD.avg, P44.sum_H I]
  have hset : (Finset.univ.filter fun x => I.H x ≤ (1 - η) * U)
      = Finset.univ.filter fun x => I.H x - McD.avg I.H ≤ -t := by
    apply Finset.filter_congr
    intro x _
    rw [havg, sub_zero, ht, abs_of_neg hU]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine htail.trans (le_of_eq ?_)
  rw [Real.rpow_def_of_pos two_pos, show (2 : ℝ) ^ n = Real.exp (n * Real.log 2) by
    rw [Real.exp_nat_mul, Real.exp_log two_pos], ← Real.exp_add]
  congr 1
  rw [hS, ht]
  unfold WCSP.cTail WCSP.D
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp
  ring

/-- The correction term of the ball lower bound. -/
noncomputable def gfun (n : ℕ) : ℝ := 1 + Real.logb 2 (Real.exp 1 * ((n : ℝ) + 1) * ((n : ℝ) + 2))

lemma gfun_ge (m : ℕ) : 1 ≤ gfun m := by
  unfold gfun
  have : 0 ≤ Real.logb 2 (Real.exp 1 * ((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
    apply Real.logb_nonneg one_lt_two
    have h1 : (1 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h2 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h3 : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ Real.exp 1 * ((m : ℝ) + 1) * ((m : ℝ) + 2) := by gcongr
  linarith

lemma gfun_littleO : IsLittleON gfun := by
  unfold IsLittleON
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have h1 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    refine (h.comp hn).congr fun n => ?_
    simp only [Function.comp, pow_one]
    congr 1
    ring
  have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) / (n : ℝ)) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    refine (h.comp hn).congr fun n => ?_
    simp only [Function.comp, pow_one]
    congr 1
    ring
  have h3 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h4 := h3.add ((h3.add (h1.add h2)).const_mul (1 / Real.log 2))
  simp only [add_zero, mul_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp only [gfun]
  rw [Real.logb, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp]
  field_simp
  ring

/-- Lower bound on the size of the searched balls. -/
lemma ball_lower (I : WCSP n k) (η U : ℝ) (hη0 : 0 < η) (x : Cube n) :
    (2 : ℝ) ^ (I.cBall η U * n - gfun n) ≤ (restrictedBall I.light x (I.rU η U)).card := by
  classical
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set θ := η * |U| / (I.LambdaMax * I.Sigma) with hθ
  have hcB : I.cBall η U = h θ / 2 := rfl
  rw [hcB]
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    apply div_nonneg (mul_nonneg hη0.le (abs_nonneg _))
    exact mul_nonneg (T35.LambdaMax_nonneg I) (T35.Sigma_nonneg I)
  have hhle : ∀ u : ℝ, h u ≤ 1 := by
    intro u
    unfold h
    rw [div_le_one hl2]
    exact Real.binEntropy_le_log_two
  set N := n / 2 with hN
  have hNn : (N : ℝ) ≤ n / 2 := Nat.cast_div_le
  have hNn' : ((n : ℝ) - 1) / 2 ≤ N := by
    have h1 : n ≤ 2 * N + 1 := by omega
    have h2 : (n : ℝ) ≤ 2 * N + 1 := by exact_mod_cast h1
    linarith
  have hNL : N ≤ I.light.card := by
    have h1 := lemma_5_4 I
    have h2 : (N : ℝ) ≤ I.light.card := le_trans hNn h1
    exact_mod_cast h2
  have hcard1 : 1 ≤ (restrictedBall I.light x (I.rU η U)).card := by
    apply Finset.card_pos.mpr
    refine ⟨x, ?_⟩
    simp [restrictedBall]
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · have hn1 : n ≤ 1 := by omega
    have hn1' : (n : ℝ) ≤ 1 := by exact_mod_cast hn1
    have hn0' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (2 : ℝ) ^ (h θ / 2 * n - gfun n) ≤ 2 ^ (0 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le one_le_two
          have h1 := hhle θ
          have h2 := gfun_ge n
          nlinarith
      _ = 1 := Real.rpow_zero 2
      _ ≤ _ := by exact_mod_cast hcard1
  · set t := min θ (1 / 2) with ht
    have ht0 : 0 ≤ t := le_min hθ0 (by norm_num)
    have ht1 : t ≤ 1 / 2 := min_le_right _ _
    have htθ : t ≤ θ := min_le_left _ _
    have hht : h θ ≤ h t := by
      rcases le_or_gt θ (1 / 2) with hle | hlt
      · rw [ht, min_eq_left hle]
      · rw [ht, min_eq_right hlt.le]
        have h12 : h (1 / 2) = 1 := by
          unfold h
          rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
          field_simp
        rw [h12]
        exact hhle θ
    have hht0 : 0 ≤ h t := by
      unfold h
      exact div_nonneg (Real.binEntropy_nonneg ht0 (by linarith)) hl2.le
    have hn2 : (2 : ℝ) ≤ n := by
      have : 2 ≤ n := by omega
      exact_mod_cast this
    set r0 := ⌊(N : ℝ) * t⌋₊ with hr0
    have hr0r : r0 ≤ I.rU η U := by
      apply Nat.floor_le_floor
      have h1 : (N : ℝ) * t ≤ (n / 2) * θ := by
        have := mul_le_mul hNn htθ ht0 (by positivity)
        linarith
      have h2 : (n / 2 : ℝ) * θ = η * |U| / (2 * I.LambdaMax * I.davg) := by
        rw [hθ]
        unfold WCSP.davg
        have hn0 : (n : ℝ) ≠ 0 := by linarith
        rcases eq_or_ne I.LambdaMax 0 with hΛ | hΛ
        · simp [hΛ]
        rcases eq_or_ne I.Sigma 0 with hSig | hSig
        · simp [hSig]
        field_simp
      linarith
    have h56 := lemma_5_6 N hNpos t ht0 ht1
    have hchoose : (N.choose r0 : ℝ) ≤ (restrictedBall I.light x (I.rU η U)).card := by
      have h1 : N.choose r0 ≤ I.light.card.choose r0 := Nat.choose_le_choose r0 hNL
      have h2 := T35.choose_le_card_restrictedBall I.light x (I.rU η U) r0 hr0r
      exact_mod_cast h1.trans h2
    have hpos : 0 < Real.exp 1 * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
    have hNpos' : (0 : ℝ) < N := by exact_mod_cast hNpos
    calc (2 : ℝ) ^ (h θ / 2 * n - gfun n)
        = 2 ^ (h θ / 2 * n - 1) / (Real.exp 1 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
          simp only [gfun]
          rw [show h θ / 2 * n - (1 + Real.logb 2 (Real.exp 1 * ((n : ℝ) + 1) * ((n : ℝ) + 2)))
              = (h θ / 2 * n - 1) - Real.logb 2 (Real.exp 1 * ((n : ℝ) + 1) * ((n : ℝ) + 2))
              by ring]
          rw [Real.rpow_sub two_pos, Real.rpow_logb two_pos (by norm_num) hpos]
      _ ≤ 2 ^ ((N : ℝ) * h t) / (Real.exp 1 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
          apply div_le_div_of_nonneg_right _ hpos.le
          apply Real.rpow_le_rpow_of_exponent_le one_le_two
          have e1 := mul_le_mul_of_nonneg_right hNn' hht0
          have e2 : (n : ℝ) * h θ ≤ n * h t := mul_le_mul_of_nonneg_left hht (by linarith)
          have e3 := hhle t
          nlinarith
      _ ≤ 2 ^ ((N : ℝ) * h t) / (Real.exp 1 * N * (N + 1)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          have hNn2 : (N : ℝ) ≤ n := by linarith
          have he : 0 < Real.exp 1 := Real.exp_pos 1
          gcongr
          all_goals linarith
      _ ≤ N.choose r0 := h56
      _ ≤ _ := hchoose

/-- Upper bound on the size of the searched balls. -/
lemma ball_upper (I : WCSP n k) (hm : 0 < I.m) (η U : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (hUW : -I.W ≤ U) (hU : U < 0) (x : Cube n) :
    ((restrictedBall I.light x (I.rU η U)).card : ℝ) ≤ 2 ^ ((1 - I.cU η U) * n) := by
  classical
  have hΛ1 := LambdaMax_ge_one I hm
  have hSpos := Sigma_pos I hm
  have hnpos := n_pos I hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  set θ := η * |U| / (I.LambdaMax * I.Sigma) with hθ
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    apply div_nonneg (mul_nonneg hη0.le (abs_nonneg _))
    positivity
  have hθη : θ ≤ η / 2 := by
    rw [hθ, div_le_iff₀ (by positivity)]
    have h1 := LSigma_ge I
    have h2 : |U| ≤ I.W := by
      rw [abs_of_neg hU]
      linarith
    nlinarith
  have hent := ent_ineq η θ hη0 hη1 hθ0 hθη
  have hcU : I.cU η U ≤ min (h θ / 2) (2 * (1 - η) ^ 2 * θ ^ 2 / (η ^ 2 * Real.log 2)) := by
    unfold WCSP.cU
    apply min_le_min (le_refl _)
    unfold WCSP.cTail
    have hD := D_ge_one I hm
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [hθ]
    have e : 2 * (1 - η) ^ 2 * (η * |U| / (I.LambdaMax * I.Sigma)) ^ 2 / (η ^ 2 * Real.log 2)
        = 2 * (1 - η) ^ 2 / Real.log 2 * (1 / (I.LambdaMax ^ 2)) * (|U| / I.Sigma) ^ 2 := by
      field_simp
    rw [e]
    have h1 : 1 / (I.LambdaMax ^ 2 * I.D) ≤ 1 / I.LambdaMax ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [sq_nonneg I.LambdaMax]
    have h2 : 0 ≤ 2 * (1 - η) ^ 2 / Real.log 2 := by positivity
    have h3 : 0 ≤ (|U| / I.Sigma) ^ 2 := sq_nonneg _
    calc 2 * (1 - η) ^ 2 / Real.log 2 * (1 / (I.LambdaMax ^ 2 * I.D)) * (|U| / I.Sigma) ^ 2
        ≤ 2 * (1 - η) ^ 2 / Real.log 2 * (1 / I.LambdaMax ^ 2) * (|U| / I.Sigma) ^ 2 := by
          gcongr
      _ = _ := rfl
  have hcU_le : I.cU η U ≤ 1 / 2 := by
    have h1 : I.cU η U ≤ h θ / 2 := hcU.trans (min_le_left _ _)
    have h2 : h θ ≤ 1 := by
      unfold h
      rw [div_le_one (Real.log_pos one_lt_two)]
      exact Real.binEntropy_le_log_two
    linarith
  have hexp0 : 0 ≤ (1 - I.cU η U) * n := by
    apply mul_nonneg (by linarith) hnR.le
  set r := I.rU η U with hr
  have hrθ : (r : ℝ) ≤ θ * n / 2 := by
    have h1 : (r : ℝ) ≤ η * |U| / (2 * I.LambdaMax * I.davg) := by
      rw [hr]
      unfold WCSP.rU
      apply Nat.floor_le
      apply div_nonneg (mul_nonneg hη0.le (abs_nonneg _))
      unfold WCSP.davg
      positivity
    have h2 : η * |U| / (2 * I.LambdaMax * I.davg) = θ * n / 2 := by
      rw [hθ]
      unfold WCSP.davg
      field_simp
    linarith
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · have hcard : (restrictedBall I.light x r).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [restrictedBall, Finset.mem_filter, Finset.mem_univ, true_and, hr0,
        nonpos_iff_eq_zero, hammingDist_eq_zero] at ha hb
      rw [← ha.2, ← hb.2]
    calc ((restrictedBall I.light x r).card : ℝ) ≤ 1 := by exact_mod_cast hcard
      _ ≤ 2 ^ ((1 - I.cU η U) * n) := Real.one_le_rpow one_le_two hexp0
  · have hsub : restrictedBall I.light x r ⊆ ball x r := by
      intro y hy
      simp only [restrictedBall, ball, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hy.2
    have hrn : (r : ℝ) / n ≤ θ / 2 := by
      rw [div_le_iff₀ hnR]
      linarith
    have hrn2 : (r : ℝ) / n ≤ 1 / 2 := by linarith
    have hrn0 : 0 ≤ (r : ℝ) / n := by positivity
    have hball := ball_card_le x r hnpos hrpos hrn2
    calc ((restrictedBall I.light x r).card : ℝ) ≤ (ball x r).card := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ Real.exp (n * Real.binEntropy ((r : ℝ) / n)) := hball
      _ = 2 ^ (n * h ((r : ℝ) / n)) := by
          rw [Real.rpow_def_of_pos two_pos]
          unfold h
          congr 1
          field_simp
      _ ≤ 2 ^ (n * h (θ / 2)) := by
          apply Real.rpow_le_rpow_of_exponent_le one_le_two
          exact mul_le_mul_of_nonneg_left (h_mono hrn0 hrn (by linarith)) hnR.le
      _ ≤ 2 ^ ((1 - I.cU η U) * n) := by
          apply Real.rpow_le_rpow_of_exponent_le one_le_two
          have : h (θ / 2) ≤ 1 - I.cU η U := by linarith
          nlinarith

end C2

namespace C3

variable {n k : ℕ}

lemma C_ge (I : WCSP n k) (j : Fin I.m) (x : Cube n) : -(I.w j : ℝ) ≤ I.C j x := by
  unfold WCSP.C
  split_ifs
  · exact le_refl _
  · have hs : (I.numSat j : ℝ) < 2 ^ I.arity j := by exact_mod_cast T35.numSat_lt I j
    have hw : (0 : ℝ) < I.w j := by exact_mod_cast I.w_pos j
    have : 0 ≤ (I.numSat j : ℝ) / (2 ^ I.arity j - I.numSat j) * I.w j :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by linarith)) hw.le
    linarith

lemma H_ge (I : WCSP n k) (x : Cube n) : -I.W ≤ I.H x := by
  unfold WCSP.H WCSP.W
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun j _ => C_ge I j x

lemma absHmin_le (I : WCSP n k) : |Hmin I.H| ≤ I.W := by
  rw [abs_of_nonpos (T35.Hmin_nonpos I)]
  obtain ⟨y, -, hy⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty I.H
  have : Hmin I.H = I.H y := hy
  rw [this]
  linarith [H_ge I y]

lemma davg_pos (I : WCSP n k) (hm : 0 < I.m) : 0 < I.davg := by
  unfold WCSP.davg
  have := C2.Sigma_pos I hm
  have : (0 : ℝ) < n := by exact_mod_cast C2.n_pos I hm
  positivity

lemma B_pos (I : WCSP n k) (hm : 0 < I.m) (η : ℝ) (hη : 0 < η) : 0 < I.Bη η := by
  unfold WCSP.Bη
  have := C2.LambdaMax_ge_one I hm
  have := davg_pos I hm
  have : (0 : ℝ) < I.LambdaMax := by linarith
  positivity

lemma BW_le (I : WCSP n k) (hm : 0 < I.m) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    I.Bη η * I.W ≤ n := by
  unfold WCSP.Bη WCSP.davg
  have hΛ := C2.LambdaMax_ge_one I hm
  have hS := C2.Sigma_pos I hm
  have hn : (0 : ℝ) < n := by exact_mod_cast C2.n_pos I hm
  have h2 := C2.LSigma_ge I
  have hW := C2.W_nonneg I
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have e : (n : ℝ) * (2 * I.LambdaMax * (I.Sigma / n)) = 2 * I.LambdaMax * I.Sigma := by
    field_simp
  rw [e]
  nlinarith

lemma Ucand_rat (I : WCSP n k) (hm : 0 < I.m) (η : ℚ) (r : ℕ) :
    ∃ q : ℚ, (q : ℝ) = I.Ucand η r := by
  classical
  haveI : Nonempty (Fin I.m) := ⟨⟨0, hm⟩⟩
  obtain ⟨j0, hj0⟩ := exists_eq_ciSup_of_finite (f := I.Lambda)
  set qΛ : ℚ := 2 ^ I.arity j0 / (2 ^ I.arity j0 - I.numSat j0) with hqΛdef
  have hqΛ : (qΛ : ℝ) = I.LambdaMax := by
    unfold WCSP.LambdaMax
    rw [← hj0]
    unfold WCSP.Lambda
    rw [hqΛdef]
    push_cast
    rfl
  set qS : ℚ := ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i ∈ I.vars j), I.w j with hqSdef
  have hqS : (qS : ℝ) = I.Sigma := by
    unfold WCSP.Sigma WCSP.deg
    rw [hqSdef]
    push_cast
    rfl
  refine ⟨-(r : ℚ) / ((η : ℚ) / (2 * qΛ * (qS / n))), ?_⟩
  unfold WCSP.Ucand WCSP.Bη WCSP.davg
  push_cast
  rw [hqΛ, hqS]

lemma binEntropy_subadd (a b : ℝ) (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1) :
    Real.binEntropy a ≤ Real.binEntropy b + Real.binEntropy (a - b) := by
  rcases eq_or_lt_of_le (hb.trans hba) with ha0 | hapos
  · have hb0 : b = 0 := by linarith
    subst hb0
    rw [← ha0]
    simp
  have hc := Real.strictConcave_binEntropy.concaveOn
  have key : ∀ t, 0 ≤ t → t ≤ 1 → t * Real.binEntropy a ≤ Real.binEntropy (t * a) := by
    intro t ht0 ht1
    have h := hc.2 (show a ∈ Set.Icc (0 : ℝ) 1 from ⟨hapos.le, ha⟩)
      (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_refl 0, zero_le_one⟩) ht0
      (by linarith : (0 : ℝ) ≤ 1 - t) (by ring)
    simpa [Real.binEntropy_zero, smul_eq_mul] using h
  have h1 := key (b / a) (div_nonneg hb hapos.le) (by rw [div_le_one hapos]; exact hba)
  have h2 := key ((a - b) / a) (div_nonneg (by linarith) hapos.le)
    (by rw [div_le_one hapos]; linarith)
  rw [div_mul_cancel₀ _ hapos.ne'] at h1 h2
  have e : b / a * Real.binEntropy a + (a - b) / a * Real.binEntropy a = Real.binEntropy a := by
    field_simp
    ring
  linarith

noncomputable def Lfun (n : ℕ) : ℝ := (1 + Real.log ((n : ℝ) + 1)) / Real.log 2 + 2

lemma Lfun_nonneg (n : ℕ) : 0 ≤ Lfun n := by
  unfold Lfun
  have : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  positivity

lemma h_nonneg (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ h x := by
  unfold h
  exact div_nonneg (Real.binEntropy_nonneg hx0 hx1) (Real.log_pos one_lt_two).le

lemma h_le_one (x : ℝ) : h x ≤ 1 := by
  unfold h
  rw [div_le_one (Real.log_pos one_lt_two)]
  exact Real.binEntropy_le_log_two

lemma n_h_le (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 2 / n) :
    n * h x / 2 ≤ Lfun n := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : 0 ≤ (1 + Real.log ((n : ℝ) + 1)) / Real.log 2 := by
    have : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
    positivity
  rcases lt_or_ge n 4 with hn4 | hn4
  · have hn3 : (n : ℝ) ≤ 3 := by exact_mod_cast (by omega : n ≤ 3)
    have h1 := h_le_one x
    unfold Lfun
    nlinarith
  · have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    have hnpos : (0 : ℝ) < n := by linarith
    have hx12 : 2 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hnpos]; linarith
    have hmono : h x ≤ h (2 / n) := C2.h_mono hx0 hx hx12
    have hcrude := C2.ent_crude (2 / n) (by positivity) (by linarith)
    have hlog : Real.log (1 / (2 / (n : ℝ))) ≤ Real.log ((n : ℝ) + 1) := by
      apply Real.log_le_log (by positivity)
      rw [one_div_div]
      linarith
    calc (n : ℝ) * h x / 2 ≤ n * h (2 / n) / 2 := by gcongr
      _ ≤ n * ((2 / n) * (1 + Real.log (1 / (2 / (n : ℝ)))) / Real.log 2) / 2 := by gcongr
      _ = (1 + Real.log (1 / (2 / (n : ℝ)))) / Real.log 2 := by field_simp
      _ ≤ (1 + Real.log ((n : ℝ) + 1)) / Real.log 2 := by gcongr
      _ ≤ Lfun n := by unfold Lfun; linarith

lemma cU_nonneg (I : WCSP n k) (η U : ℝ) (hη0 : 0 < η) (hθ : η * |U| / (I.LambdaMax * I.Sigma) ≤ 1) :
    0 ≤ I.cU η U := by
  unfold WCSP.cU WCSP.cBall WCSP.cTail
  apply le_min
  · have : 0 ≤ η * |U| / (I.LambdaMax * I.Sigma) := by
      apply div_nonneg (mul_nonneg hη0.le (abs_nonneg _))
      exact mul_nonneg (T35.LambdaMax_nonneg I) (T35.Sigma_nonneg I)
    have := h_nonneg _ this hθ
    linarith
  · have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hD : 0 ≤ I.D := by
      unfold WCSP.D
      apply div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _))
      exact sq_nonneg _
    have : 0 ≤ 1 / (I.LambdaMax ^ 2 * I.D) := by positivity
    positivity

lemma cU_mono (I : WCSP n k) (hm : 0 < I.m) (η U U' : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (h1 : |U| ≤ |U'|) (h2 : |U'| ≤ I.W) : I.cU η U ≤ I.cU η U' := by
  have hΛ := C2.LambdaMax_ge_one I hm
  have hS := C2.Sigma_pos I hm
  have hLS := C2.LSigma_ge I
  unfold WCSP.cU
  apply min_le_min
  · unfold WCSP.cBall
    have hθ' : η * |U'| / (I.LambdaMax * I.Sigma) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have e1 : η * |U'| ≤ 1 * |U'| := mul_le_mul_of_nonneg_right hη1.le (abs_nonneg U')
      linarith
    have hθle : η * |U| / (I.LambdaMax * I.Sigma) ≤ η * |U'| / (I.LambdaMax * I.Sigma) := by
      gcongr
    have hθ0 : 0 ≤ η * |U| / (I.LambdaMax * I.Sigma) := by positivity
    have := C2.h_mono hθ0 hθle hθ'
    linarith
  · unfold WCSP.cTail
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hD := C2.D_ge_one I hm
    have hc : 0 ≤ 2 * (1 - η) ^ 2 / Real.log 2 * (1 / (I.LambdaMax ^ 2 * I.D)) := by positivity
    apply mul_le_mul_of_nonneg_left _ hc
    have : |U| / I.Sigma ≤ |U'| / I.Sigma := by gcongr
    have h0 : 0 ≤ |U| / I.Sigma := by positivity
    exact pow_le_pow_left₀ h0 this 2

end C3


namespace C2M

variable {k : ℕ}

set_option maxHeartbeats 1000000 in
/-- `SearchBounded(U, δ)` with an explicit dependence on `δ`. -/
lemma main (e : ℝ) (hη0' : 0 < e) (hη1' : e < 1) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (n : ℕ) (I : WCSP n k) (hm : 0 < I.m) (u : ℝ) (hUW : -I.W ≤ u) (hu0 : u < 0) :
    (Hmin I.H ≤ u →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Z : ℕ → Ω → Cube n), IsUniformSource P Z →
        1 - δ ≤ P.real {ω | ∃ y, I.searchBounded e u δ (fun j => Z j ω) = some y ∧
          I.H y = Hmin I.H}) ∧
    (u < Hmin I.H → ∀ z : ℕ → Cube n, I.searchBounded e u δ z = none) ∧
    ∀ z : ℕ → Cube n, (I.searchBoundedSteps e u δ z : ℝ) ≤
      (Real.log (2 / δ) + 2 + (2 / δ) * (Real.log (2 / δ) + 1)) *
        2 ^ ((1 - I.cU e u) * n + C2.gfun n) := by
  classical
  set ℓ := Real.log (2 / δ) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  set Kc : ℝ := ℓ + 2 + (2 / δ) * (ℓ + 1) with hKc
  have hKc1 : 1 ≤ Kc := by
    have : 0 ≤ (2 / δ) * (ℓ + 1) := by positivity
    linarith
  have hKc0 : 0 < Kc := by linarith
  have hnpos := C2.n_pos I hm
  have h2n : ((Fintype.card (Cube n) : ℕ) : ℝ) = (2 : ℝ) ^ n := by
    simp [Cube]
  set V := I.VU e u with hVdef
  have hVball : ∀ x, (restrictedBall I.light x (I.rU e u)).card = V :=
    fun x => T35.card_restrictedBall_eq _ x _ _
  have hV1 : 1 ≤ V := by
    rw [← hVball (fun _ => false)]
    apply Finset.card_pos.mpr
    exact ⟨fun _ => false, by simp [restrictedBall]⟩
  have hVpos : (0 : ℝ) < V := by exact_mod_cast hV1
  have hV2n : (V : ℝ) ≤ 2 ^ n := by
    rw [← h2n, ← hVball (fun _ => false)]
    exact_mod_cast Finset.card_le_univ _
  set N := I.sbN e u δ with hNdef
  set cap := I.sbCap e u δ with hcapdef
  have hN : (N : ℝ) ≤ (2 ^ n / (V : ℝ)) * ℓ + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (2 ^ n / (V : ℝ)) * ℓ by positivity)
    exact this.le
  have hNge : (2 ^ n / (V : ℝ)) * ℓ ≤ N := Nat.le_ceil _
  have hTmax0 : 0 ≤ I.Tmax e u := by unfold WCSP.Tmax; positivity
  have hcapge : (2 / δ) * N * I.Tmax e u / 2 ^ n ≤ cap := Nat.le_ceil _
  have hcap : (cap : ℝ) ≤ (2 / δ) * N * I.Tmax e u / 2 ^ n + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (2 / δ) * N * I.Tmax e u / 2 ^ n by positivity)
    exact this.le
  -- part 2
  have hpart2 : u < Hmin I.H → ∀ z : ℕ → Cube n, I.searchBounded e u δ z = none := by
    intro hlt z
    unfold WCSP.searchBounded
    split_ifs with h1 h2 h3
    · rfl
    · exfalso
      have := Finset.inf'_le I.H
        (Finset.mem_univ ((I.sbFound e u δ z).exists_min_image I.H h2).choose)
      have hH : Hmin I.H ≤ I.H ((I.sbFound e u δ z).exists_min_image I.H h2).choose := this
      linarith
    · rfl
    · rfl
  -- part 3
  have hpart3 : ∀ z : ℕ → Cube n,
      (I.searchBoundedSteps e u δ z : ℝ) ≤ Kc * 2 ^ ((1 - I.cU e u) * n + C2.gfun n) := by
    intro z
    have hsteps : (I.searchBoundedSteps e u δ z : ℝ) ≤ N + cap * V := by
      unfold WCSP.searchBoundedSteps
      split_ifs with hc
      · push_cast
        have : (0 : ℝ) ≤ cap * V := by positivity
        linarith
      · push_neg at hc
        have hsum : ∑ i ∈ I.sbRetained e u δ z, ((restrictedBall I.light (z i) (I.rU e u)).card : ℝ)
            = (I.sbRetained e u δ z).card * V := by
          rw [Finset.sum_congr rfl (fun i _ => by rw [hVball]), Finset.sum_const, nsmul_eq_mul]
        push_cast
        rw [hsum]
        have hc' : ((I.sbRetained e u δ z).card : ℝ) ≤ cap := by exact_mod_cast hc
        have := mul_le_mul_of_nonneg_right hc' hVpos.le
        linarith
    set E := (1 - I.cU e u) * n with hE
    have hcU_le : I.cU e u ≤ 1 / 2 := by
      have h1 : I.cU e u ≤ I.cBall e u := min_le_left _ _
      have h2 : I.cBall e u ≤ 1 / 2 := by
        unfold WCSP.cBall h
        have : Real.binEntropy (e * |u| / (I.LambdaMax * I.Sigma)) ≤ Real.log 2 :=
          Real.binEntropy_le_log_two
        have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        rw [div_div, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hE0 : 0 ≤ E := mul_nonneg (by linarith) hnR.le
    have h2E : (1 : ℝ) ≤ 2 ^ E := Real.one_le_rpow one_le_two hE0
    have hg1 := C2.gfun_ge n
    have h2Eg : (2 : ℝ) ^ E ≤ 2 ^ (E + C2.gfun n) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have hTmax : I.Tmax e u ≤ 2 ^ E := by
      unfold WCSP.Tmax
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      have : I.cU e u ≤ I.cTail e u := min_le_right _ _
      rw [hE]
      nlinarith
    have hVup : (V : ℝ) ≤ 2 ^ E := by
      rw [← hVball (fun _ => false)]
      exact C2.ball_upper I hm e u hη0' hη1' hUW hu0 _
    have hVlow : (2 : ℝ) ^ n / V ≤ 2 ^ (E + C2.gfun n) := by
      have hl := C2.ball_lower I e u hη0' (fun _ => false)
      rw [hVball] at hl
      have hlpos : (0 : ℝ) < 2 ^ (I.cBall e u * n - C2.gfun n) := Real.rpow_pos_of_pos two_pos _
      calc (2 : ℝ) ^ n / V ≤ 2 ^ n / 2 ^ (I.cBall e u * n - C2.gfun n) :=
            div_le_div_of_nonneg_left (by positivity) hlpos hl
        _ = 2 ^ ((n : ℝ) - (I.cBall e u * n - C2.gfun n)) := by
            rw [Real.rpow_sub two_pos (n : ℝ) (I.cBall e u * n - C2.gfun n), Real.rpow_natCast]
        _ ≤ 2 ^ (E + C2.gfun n) := by
            apply Real.rpow_le_rpow_of_exponent_le one_le_two
            have : I.cU e u ≤ I.cBall e u := min_le_left _ _
            rw [hE]
            nlinarith
    have h2npos : (0 : ℝ) < 2 ^ n := by positivity
    have hNV : (N : ℝ) * V / 2 ^ n ≤ ℓ + 1 := by
      rw [div_le_iff₀ h2npos]
      have h1 : (N : ℝ) * V ≤ ((2 ^ n / (V : ℝ)) * ℓ + 1) * V :=
        mul_le_mul_of_nonneg_right hN hVpos.le
      have h2 : ((2 ^ n / (V : ℝ)) * ℓ + 1) * V = 2 ^ n * ℓ + V := by
        field_simp
      nlinarith
    have hcapV : (cap : ℝ) * V ≤ (2 / δ) * (ℓ + 1) * I.Tmax e u + V := by
      have h1 : (cap : ℝ) * V ≤ ((2 / δ) * N * I.Tmax e u / 2 ^ n + 1) * V :=
        mul_le_mul_of_nonneg_right hcap hVpos.le
      have h2 : ((2 / δ) * N * I.Tmax e u / 2 ^ n + 1) * V
          = (2 / δ) * I.Tmax e u * ((N : ℝ) * V / 2 ^ n) + V := by
        field_simp
      have h3 : (2 / δ) * I.Tmax e u * ((N : ℝ) * V / 2 ^ n) ≤ (2 / δ) * I.Tmax e u * (ℓ + 1) :=
        mul_le_mul_of_nonneg_left hNV (by positivity)
      nlinarith
    have hfinal : (N : ℝ) + cap * V ≤ Kc * 2 ^ (E + C2.gfun n) := by
      have hNb : (N : ℝ) ≤ ℓ * 2 ^ (E + C2.gfun n) + 2 ^ (E + C2.gfun n) := by
        have : (2 ^ n / (V : ℝ)) * ℓ ≤ 2 ^ (E + C2.gfun n) * ℓ :=
          mul_le_mul_of_nonneg_right hVlow hℓ0
        nlinarith
      have hTb : (2 / δ) * (ℓ + 1) * I.Tmax e u ≤ (2 / δ) * (ℓ + 1) * 2 ^ (E + C2.gfun n) :=
        mul_le_mul_of_nonneg_left (hTmax.trans h2Eg) (by positivity)
      rw [hKc]
      nlinarith
    calc (I.searchBoundedSteps e u δ z : ℝ) ≤ N + cap * V := hsteps
      _ ≤ Kc * 2 ^ (E + C2.gfun n) := hfinal
  -- part 1
  have hpart1 : Hmin I.H ≤ u →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Z : ℕ → Ω → Cube n), IsUniformSource P Z →
        1 - δ ≤ P.real {ω | ∃ y, I.searchBounded e u δ (fun j => Z j ω) = some y ∧
          I.H y = Hmin I.H} := by
    intro hle Ω _ P _ Z hZ
    obtain ⟨hZm, hZind, hZlaw⟩ := hZ
    have hall : ∀ s : Set (Cube n), MeasurableSet s := fun s => s.toFinite.measurableSet
    obtain ⟨xstar, -, hxmin⟩ := Finset.univ.exists_min_image I.H Finset.univ_nonempty
    have hxstar : I.H xstar = Hmin I.H := by
      apply le_antisymm
      · obtain ⟨y, -, hy⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty I.H
        rw [Hmin, hy]
        exact hxmin y (Finset.mem_univ y)
      · exact Finset.inf'_le _ (Finset.mem_univ xstar)
    set S := restrictedBall I.light xstar (I.rU e u) with hSdef
    have hST : ∀ x ∈ S, I.H x ≤ (1 - e) * u := by
      intro x hx
      have h34 := proposition_3_4 I xstar hxstar (I.rU e u) x hx
      have hD0 : 0 ≤ 2 * I.LambdaMax * I.davg := by
        have := T35.LambdaMax_nonneg I
        have := T35.davg_nonneg I
        positivity
      have hbound : 2 * I.LambdaMax * I.davg * (I.rU e u : ℝ) ≤ e * |u| := by
        rcases hD0.lt_or_eq with hpos | hzero
        · have hfl : ((I.rU e u : ℕ) : ℝ) ≤ e * |u| / (2 * I.LambdaMax * I.davg) :=
            Nat.floor_le (div_nonneg (mul_nonneg hη0'.le (abs_nonneg _)) hpos.le)
          rw [le_div_iff₀ hpos] at hfl
          linarith
        · rw [← hzero, zero_mul]
          exact mul_nonneg hη0'.le (abs_nonneg _)
      rw [abs_of_neg hu0] at hbound
      nlinarith
    have hSball : ∀ x ∈ S, xstar ∈ restrictedBall I.light x (I.rU e u) := by
      intro x hx
      simp only [hSdef, restrictedBall, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨fun i hi => hx.1 i (Ne.symm hi), by rw [hammingDist_comm]; exact hx.2⟩
    have hScard : (S.card : ℝ) = V := by rw [hSdef, hVball]
    have hlaw : ∀ j (E : Finset (Cube n)), P.real (Z j ⁻¹' ↑E) = E.card / 2 ^ n := by
      intro j E
      rw [measureReal_def, ← Measure.map_apply (hZm j) (hall _), hZlaw j, uniformOn_univ,
        Measure.count_apply_finset, ENNReal.toReal_div]
      simp [Cube]
    set T : Finset (Cube n) := Finset.univ.filter fun x => I.H x ≤ (1 - e) * u with hTdef
    set A : Set Ω := {ω | ∃ j ∈ Finset.range N, Z j ω ∈ S} with hA
    set B : Set Ω := {ω | (I.sbRetained e u δ (fun j => Z j ω)).card ≤ cap} with hB
    have hsub : A ∩ B ⊆ {ω | ∃ y, I.searchBounded e u δ (fun j => Z j ω) = some y ∧
        I.H y = Hmin I.H} := by
      rintro ω ⟨⟨j, hjN, hjS⟩, hBω⟩
      have hjR : j ∈ I.sbRetained e u δ (fun j => Z j ω) := by
        simp only [WCSP.sbRetained, Finset.mem_filter]
        exact ⟨hjN, hST _ hjS⟩
      have hxF : xstar ∈ I.sbFound e u δ (fun j => Z j ω) := by
        simp only [WCSP.sbFound, Finset.mem_biUnion]
        exact ⟨j, hjR, hSball _ hjS⟩
      have hne : (I.sbFound e u δ (fun j => Z j ω)).Nonempty := ⟨xstar, hxF⟩
      have hspec := ((I.sbFound e u δ (fun j => Z j ω)).exists_min_image I.H hne).choose_spec
      have hy0le : I.H ((I.sbFound e u δ (fun j => Z j ω)).exists_min_image I.H hne).choose
          ≤ Hmin I.H := by
        rw [← hxstar]
        exact hspec.2 xstar hxF
      simp only [Set.mem_setOf_eq]
      unfold WCSP.searchBounded
      rw [if_neg (not_lt.mpr hBω), dif_pos hne, if_pos (by linarith)]
      exact ⟨_, rfl, le_antisymm hy0le (Finset.inf'_le _ (Finset.mem_univ _))⟩
    -- `P(Aᶜ) ≤ δ/2`
    have hAc : P.real Aᶜ ≤ δ / 2 := by
      have hAc_eq : Aᶜ = ⋂ j ∈ Finset.range N, Z j ⁻¹' (↑S : Set (Cube n))ᶜ := by
        ext ω
        simp [hA]
      rw [hAc_eq, measureReal_def, hZind.meas_biInter (S := Finset.range N)
        (fun j _ => ⟨_, hall _, rfl⟩), ENNReal.toReal_prod]
      have hfac : ∀ j ∈ Finset.range N, (P (Z j ⁻¹' (↑S : Set (Cube n))ᶜ)).toReal
          = 1 - S.card / 2 ^ n := by
        intro j _
        rw [← measureReal_def, Set.preimage_compl, probReal_compl_eq_one_sub ((hZm j) (hall _)),
          hlaw]
      rw [Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_range]
      set x : ℝ := (S.card : ℝ) / 2 ^ n with hx
      have h2npos : (0 : ℝ) < 2 ^ n := by positivity
      have hx1 : x ≤ 1 := by
        rw [hx, div_le_one h2npos, hScard]
        exact hV2n
      have hNx : ℓ ≤ N * x := by
        have h1 : (2 ^ n / (V : ℝ)) * ℓ * x = ℓ := by
          rw [hx, hScard]
          field_simp
        have hx0 : 0 ≤ x := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hNge hx0]
      calc (1 - x) ^ N ≤ (Real.exp (-x)) ^ N :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) N
        _ = Real.exp (-(N * x)) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
        _ ≤ Real.exp (-ℓ) := Real.exp_le_exp.mpr (by linarith)
        _ = δ / 2 := by
            rw [hℓ, Real.exp_neg, Real.exp_log (by positivity)]
            field_simp
    -- `P(Bᶜ) ≤ δ/2` (Markov)
    have hBc : P.real Bᶜ ≤ δ / 2 := by
      set X : Ω → ℝ := fun ω => ∑ j ∈ Finset.range N,
        (↑T : Set (Cube n)).indicator (fun _ => (1 : ℝ)) (Z j ω) with hX
      have hXcard : ∀ ω, X ω = (I.sbRetained e u δ (fun j => Z j ω)).card := by
        intro ω
        simp only [hX, Set.indicator_apply, Finset.mem_coe, hTdef, Finset.mem_filter,
          Finset.mem_univ, true_and, WCSP.sbRetained]
        rw [Finset.card_filter]
        push_cast
        rfl
      have hsubB : Bᶜ ⊆ {ω | ((cap : ℝ) + 1) ≤ X ω} := by
        intro ω hω
        simp only [hB, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hω
        simp only [Set.mem_setOf_eq, hXcard]
        exact_mod_cast hω
      have hint : ∀ j, Integrable (fun ω => (↑T : Set (Cube n)).indicator
          (fun _ => (1 : ℝ)) (Z j ω)) P := by
        intro j
        have e1 : (fun ω => (↑T : Set (Cube n)).indicator (fun _ => (1 : ℝ)) (Z j ω))
            = (Z j ⁻¹' ↑T).indicator (fun _ => (1 : ℝ)) := by
          funext ω
          simp [Set.indicator_apply]
        rw [e1]
        exact (integrable_const (1 : ℝ)).indicator ((hZm j) (hall _))
      have hXint : Integrable X P := integrable_finsetSum _ fun j _ => hint j
      have hXnn : 0 ≤ᵐ[P] X := ae_of_all _ fun ω =>
        Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have hmarkov := mul_meas_ge_le_integral_of_nonneg hXnn hXint ((cap : ℝ) + 1)
      have hEX : ∫ ω, X ω ∂P = N * (T.card / 2 ^ n) := by
        simp only [hX]
        rw [integral_finsetSum _ fun j _ => hint j]
        have hj : ∀ j ∈ Finset.range N,
            ∫ ω, (↑T : Set (Cube n)).indicator (fun _ => (1 : ℝ)) (Z j ω) ∂P
              = T.card / 2 ^ n := by
          intro j _
          have e1 : (fun ω => (↑T : Set (Cube n)).indicator (fun _ => (1 : ℝ)) (Z j ω))
              = (Z j ⁻¹' ↑T).indicator 1 := by
            funext ω
            simp [Set.indicator_apply]
          rw [e1, integral_indicator_one ((hZm j) (hall _)), hlaw]
        rw [Finset.sum_congr rfl hj, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hEX] at hmarkov
      have hK1 : (0 : ℝ) < (cap : ℝ) + 1 := by positivity
      have hTcard : (T.card : ℝ) ≤ I.Tmax e u := C2.tail_card I hm e u hη1' hu0
      have h2npos : (0 : ℝ) < 2 ^ n := by positivity
      have hNT : (N : ℝ) * (T.card / 2 ^ n) ≤ δ / 2 * ((cap : ℝ) + 1) := by
        have h1 : (N : ℝ) * (T.card / 2 ^ n) ≤ (N : ℝ) * (I.Tmax e u / 2 ^ n) := by
          gcongr
        have h2 : (N : ℝ) * (I.Tmax e u / 2 ^ n)
            = δ / 2 * ((2 / δ) * N * I.Tmax e u / 2 ^ n) := by
          field_simp
        have h3 : δ / 2 * ((2 / δ) * N * I.Tmax e u / 2 ^ n) ≤ δ / 2 * (cap : ℝ) := by
          gcongr
        nlinarith
      calc P.real Bᶜ ≤ P.real {ω | ((cap : ℝ) + 1) ≤ X ω} := measureReal_mono hsubB
        _ ≤ δ / 2 := by
            by_contra hcon
            push_neg at hcon
            have : δ / 2 * ((cap : ℝ) + 1) < ((cap : ℝ) + 1) * P.real {ω | ((cap : ℝ) + 1) ≤ X ω} := by
              nlinarith
            linarith
    have hfinal : 1 - δ ≤ P.real (A ∩ B) := by
      have h1 : P.real (A ∩ B ∪ (A ∩ B)ᶜ) ≤ P.real (A ∩ B) + P.real (A ∩ B)ᶜ :=
        measureReal_union_le _ _
      rw [Set.union_compl_self, probReal_univ] at h1
      have h2 : P.real (A ∩ B)ᶜ ≤ P.real Aᶜ + P.real Bᶜ := by
        rw [Set.compl_inter]
        exact measureReal_union_le _ _
      linarith
    exact hfinal.trans (measureReal_mono hsub)
  exact ⟨hpart1, hpart2, hpart3⟩

end C2M

namespace C47

variable {k : ℕ}

set_option maxHeartbeats 4000000 in
lemma alg (n : ℕ) (I : WCSP n k) (hm : 0 < I.m) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ × ℕ → Ω → Cube n) (hZ : IsUniformSource P Z) :
    1 - δ ≤ P.real {ω |
      (∃ y, I.loopOutput (1 / 2) δ (fun r i => Z (r, i) ω) = some y ∧ I.H y = Hmin I.H) ∧
      (I.loopSteps (1 / 2) δ (fun r i => Z (r, i) ω) : ℝ)
        ≤ 2 ^ ((1 - I.c (1 / 2)) * n + (C2.gfun n + Real.logb 2 ((n : ℝ) + 1) + Real.logb 2 7 +
          C3.Lfun n + 4 * (1 - (1 / 2 : ℝ)) ^ 2 / ((1 / 2 : ℝ) * Real.log 2))) / δ ^ 2} := by
  classical
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set Cη : ℝ := 4 * (1 - (1 / 2 : ℝ)) ^ 2 / ((1 / 2 : ℝ) * Real.log 2) with hCη
  have hCη0 : 0 ≤ Cη := by positivity
  have hnpos := C2.n_pos I hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hΛ1 := C2.LambdaMax_ge_one I hm
  have hS := C2.Sigma_pos I hm
  have hD1 := C2.D_ge_one I hm
  have hLS := C2.LSigma_ge I
  have hW0 := C2.W_nonneg I
  have hWpos : 0 < I.W := by
    unfold WCSP.W
    exact Finset.sum_pos (fun j _ => by exact_mod_cast I.w_pos j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set Hm := Hmin I.H with hHm
  have hHm0 : Hm ≤ 0 := T35.Hmin_nonpos I
  have habs : |Hm| ≤ I.W := C3.absHmin_le I
  have hc_eq : I.c (1 / 2) = I.cU (1 / 2) Hm := by
    unfold WCSP.c WCSP.cU WCSP.gamma WCSP.cTail WCSP.theta WCSP.cBall
    rw [min_comm]
  -- `Σ ≤ k W` and `Λ k ≥ 2`, `Λ ≤ 2^k`
  have hSk : I.Sigma ≤ k * I.W := by
    rw [C2.sigma_eq, WCSP.W, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hw : (0 : ℝ) < I.w j := by exact_mod_cast I.w_pos j
    have hk : (I.arity j : ℝ) ≤ k := by exact_mod_cast I.arity_le j
    nlinarith
  have hΛk : 2 ≤ I.LambdaMax * k := by
    have h1 := C2.Lambda_mul_arity I ⟨0, hm⟩
    have h2 := C2.Lambda_le_max I ⟨0, hm⟩
    have hk : (I.arity ⟨0, hm⟩ : ℝ) ≤ k := by exact_mod_cast I.arity_le _
    have h0 : 0 ≤ I.Lambda ⟨0, hm⟩ := T35.Lambda_nonneg I _
    have h3 : I.Lambda ⟨0, hm⟩ * I.arity ⟨0, hm⟩ ≤ I.LambdaMax * k :=
      mul_le_mul h2 hk (Nat.cast_nonneg _) (by linarith)
    linarith
  have hkpos : (0 : ℝ) < k := by
    have h1 := C2.arity_pos I ⟨0, hm⟩
    have h2 := I.arity_le ⟨0, hm⟩
    have : 0 < k := by unfold WCSP.arity at h1; omega
    exact_mod_cast this
  have hΛ2k : I.LambdaMax ≤ 2 ^ k := by
    haveI : Nonempty (Fin I.m) := ⟨⟨0, hm⟩⟩
    apply ciSup_le
    intro j
    unfold WCSP.Lambda
    have hs : (I.numSat j : ℝ) < 2 ^ I.arity j := by exact_mod_cast T35.numSat_lt I j
    have hs1 : (1 : ℝ) ≤ I.numSat j := by exact_mod_cast C2.numSat_pos I j
    have hk : (2 : ℝ) ^ I.arity j ≤ 2 ^ k := pow_le_pow_right₀ one_le_two (I.arity_le j)
    rw [div_le_iff₀ (by linarith)]
    have : (1 : ℝ) ≤ 2 ^ I.arity j - I.numSat j := by
      have h1 : (I.numSat j : ℝ) + 1 ≤ 2 ^ I.arity j := by
        have := T35.numSat_lt I j
        exact_mod_cast this
      linarith
    nlinarith
  obtain ⟨hZm, hZind, hZlaw⟩ := hZ
  set e : ℝ := 1 / 2 with he
  have he0 : (0 : ℝ) < e := by norm_num
  have he1 : e < 1 := by norm_num
  have hδ1' : δ < 1 / 2 := hδ1
  set ℓ := Real.log (2 / δ) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith [hδ1'])
  set Kc : ℝ := ℓ + 2 + (2 / δ) * (ℓ + 1) with hKc
  have hKc1 : 1 ≤ Kc := by
    have : 0 ≤ (2 / δ) * (ℓ + 1) := by positivity
    linarith
  have hKc7 : Kc ≤ 7 / δ ^ 2 := by
    have hℓle : ℓ ≤ 2 / δ := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / δ by positivity)
      linarith
    have hδ2 : 2 ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith [hδ1']
    have e1 : Kc ≤ 2 / δ + 2 + (2 / δ) * (2 / δ + 1) := by
      rw [hKc]
      have : (2 / δ) * (ℓ + 1) ≤ (2 / δ) * (2 / δ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have e2 : 2 / δ + 2 + (2 / δ) * (2 / δ + 1) = 4 * (1 / δ) ^ 2 + 4 * (1 / δ) + 2 := by
      field_simp
      ring
    have e3 : 7 / δ ^ 2 = 7 * (1 / δ) ^ 2 := by field_simp
    rw [e3]
    nlinarith
  set B := I.Bη e with hBdef
  have hB : 0 < B := C3.B_pos I hm e he0
  have hBW : B * I.W ≤ n := C3.BW_le I hm e he0 he1
  have hBe : B = e * n / (2 * I.LambdaMax * I.Sigma) := by
    rw [hBdef]
    unfold WCSP.Bη WCSP.davg
    field_simp
  set R := I.Rη e with hRdef
  have hRle : (R : ℝ) ≤ B * I.W := Nat.floor_le (mul_nonneg hB.le hW0)
  have hRn : (R : ℝ) ≤ n := hRle.trans hBW
  have hUc : ∀ r : ℕ, I.Ucand e r = -(r : ℝ) / B := fun r => rfl
  have hsrc : ∀ r, IsUniformSource P (fun i => Z (r, i)) := by
    intro r
    refine ⟨fun i => hZm (r, i), ?_, fun i => hZlaw (r, i)⟩
    have hinj : Function.Injective (fun i : ℕ => (r, i)) := fun a b h => (Prod.mk.inj h).2
    exact hZind.precomp hinj
  have hrange : ∀ r, 1 ≤ r → r ≤ R → -I.W ≤ I.Ucand e r ∧ I.Ucand e r < 0 := by
    intro r hr1 hrR
    rw [hUc]
    have hr1R : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have hrRR : (r : ℝ) ≤ R := by exact_mod_cast hrR
    constructor
    · rw [le_div_iff₀ hB]
      nlinarith
    · exact div_neg_of_neg_of_pos (by linarith) hB
  have habsU : ∀ r : ℕ, |I.Ucand e r| = r / B := by
    intro r
    rw [hUc, neg_div, abs_neg, abs_of_nonneg (by positivity)]
  have hθU : ∀ r, 1 ≤ r → r ≤ R → e * |I.Ucand e r| / (I.LambdaMax * I.Sigma) ≤ 1 := by
    intro r hr1 hrR
    have h1 : |I.Ucand e r| ≤ I.W := by
      have := hrange r hr1 hrR
      rw [abs_of_neg this.2]
      linarith
    rw [div_le_one (by positivity)]
    have e1 : e * |I.Ucand e r| ≤ 1 * |I.Ucand e r| :=
      mul_le_mul_of_nonneg_right he1.le (abs_nonneg _)
    linarith
  have hC2 : ∀ r, 1 ≤ r → r ≤ R →
      (Hm ≤ I.Ucand e r → 1 - δ ≤ P.real {ω | ∃ y, I.searchBounded e (I.Ucand e r) δ
        (fun i => Z (r, i) ω) = some y ∧ I.H y = Hm}) ∧
      (I.Ucand e r < Hm → ∀ z, I.searchBounded e (I.Ucand e r) δ z = none) ∧
      ∀ z, (I.searchBoundedSteps e (I.Ucand e r) δ z : ℝ) ≤
        Kc * 2 ^ ((1 - I.cU e (I.Ucand e r)) * n + C2.gfun n) := by
    intro r hr1 hrR
    have hr := hrange r hr1 hrR
    obtain ⟨p1, p2, p3⟩ := C2M.main e he0 he1 δ hδ0 hδ1 n I hm (I.Ucand e r) hr.1 hr.2
    exact ⟨fun hle => p1 hle P (fun i => Z (r, i)) (hsrc r), p2, p3⟩
  set rstar := ⌊B * |Hm|⌋₊ with hrstar
  have hBH0 : 0 ≤ B * |Hm| := mul_nonneg hB.le (abs_nonneg _)
  have hrstar_le : (rstar : ℝ) ≤ B * |Hm| := Nat.floor_le hBH0
  have hrstar_gt : B * |Hm| < rstar + 1 := Nat.lt_floor_add_one _
  have hrR : rstar ≤ R := Nat.floor_le_floor (mul_le_mul_of_nonneg_left habs hB.le)
  have hge : ∀ r : ℕ, r ≤ rstar → Hm ≤ I.Ucand e r := by
    intro r hr
    rw [hUc]
    have h1 : (r : ℝ) ≤ B * |Hm| := (Nat.cast_le.mpr hr).trans hrstar_le
    rw [le_div_iff₀ hB]
    have : Hm = -|Hm| := by rw [abs_of_nonpos hHm0]; ring
    nlinarith
  have hlt : ∀ r : ℕ, rstar < r → I.Ucand e r < Hm := by
    intro r hr
    rw [hUc]
    have h1 : B * |Hm| < r := by
      have : (rstar : ℝ) + 1 ≤ r := by exact_mod_cast hr
      linarith
    rw [div_lt_iff₀ hB]
    have : Hm = -|Hm| := by rw [abs_of_nonpos hHm0]; ring
    nlinarith
  have hcU_Hm_le : I.cU e Hm ≤ I.cBall e Hm := min_le_left _ _
  -- `(n + 1) · (7/δ²) · 2^X = 2^{X + log₂(n+1) + log₂ 7} / δ²`
  have hconv : ∀ X : ℝ, ((n : ℝ) + 1) * (7 / δ ^ 2) * 2 ^ X
      = 2 ^ (X + Real.logb 2 ((n : ℝ) + 1) + Real.logb 2 7) / δ ^ 2 := by
    intro X
    rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num)
      (by positivity), Real.rpow_logb two_pos (by norm_num) (by norm_num)]
    field_simp
  rw [hc_eq]
  rcases Nat.eq_zero_or_pos rstar with hr0 | hrpos
  · have hnone : ∀ z : ℕ → ℕ → Cube n, I.loopStage e δ z = none := by
      intro z
      unfold WCSP.loopStage descStage
      apply dif_neg
      rintro ⟨r, hr⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at hr
      have hrs : rstar < r := by rw [hr0]; exact hr.1.1
      have hnull := (hC2 r hr.1.1 hr.1.2).2.1 (hlt r hrs) (z r)
      have h2 : (I.searchBounded e (I.Ucand e r) δ (z r)).isSome = true := hr.2
      rw [hnull] at h2
      exact absurd h2 (by simp)
    have hθH : e * |Hm| / (I.LambdaMax * I.Sigma) ≤ 2 / n := by
      have h1 : B * |Hm| < 1 := by
        have := hrstar_gt
        rw [hr0] at this
        simpa using this
      rw [hBe, div_mul_eq_mul_div, div_lt_one (by positivity)] at h1
      rw [div_le_div_iff₀ (by positivity) hnR]
      nlinarith
    have hcU_H : I.cU e Hm * n ≤ C3.Lfun n := by
      have h1 := C3.n_h_le n hnpos (e * |Hm| / (I.LambdaMax * I.Sigma)) (by positivity) hθH
      have h3 : I.cBall e Hm = h (e * |Hm| / (I.LambdaMax * I.Sigma)) / 2 := rfl
      nlinarith
    have hev : {ω | (∃ y, I.loopOutput e δ (fun r i => Z (r, i) ω) = some y ∧
        I.H y = Hm) ∧ (I.loopSteps e δ (fun r i => Z (r, i) ω) : ℝ) ≤
          2 ^ ((1 - I.cU e Hm) * n + (C2.gfun n + Real.logb 2 ((n : ℝ) + 1) + Real.logb 2 7 +
            C3.Lfun n + Cη)) / δ ^ 2} = Set.univ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      constructor
      · unfold WCSP.loopOutput
        rw [hnone]
        refine ⟨_, rfl, ?_⟩
        have hspec := (Finset.univ.exists_min_image I.H Finset.univ_nonempty).choose_spec
        apply le_antisymm
        · obtain ⟨y, -, hy⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty I.H
          rw [hHm, Hmin, hy]
          exact hspec.2 y (Finset.mem_univ y)
        · exact Finset.inf'_le _ (Finset.mem_univ _)
      · unfold WCSP.loopSteps
        rw [if_pos (hnone _)]
        unfold descCost
        have hds : descStage (I.Rη e) (fun r => I.searchBounded e (I.Ucand e r) δ
            ((fun r i => Z (r, i) ω) r)) = none := hnone _
        rw [hds, Option.getD_none]
        push_cast
        have hterm : ∀ r ∈ Finset.Icc 1 R, (I.searchBoundedSteps e (I.Ucand e r) δ
            ((fun r i => Z (r, i) ω) r) : ℝ) ≤ Kc * 2 ^ ((n : ℝ) + C2.gfun n) := by
          intro r hr
          rw [Finset.mem_Icc] at hr
          refine ((hC2 r hr.1 hr.2).2.2 _).trans ?_
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          apply Real.rpow_le_rpow_of_exponent_le one_le_two
          have h0 := C3.cU_nonneg I e (I.Ucand e r) he0 (hθU r hr.1 hr.2)
          nlinarith
        have hsum := Finset.sum_le_sum hterm
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
        simp only [Nat.add_sub_cancel] at hsum
        have hg1 := C2.gfun_ge n
        have h2n : (2 : ℝ) ^ n ≤ Kc * 2 ^ ((n : ℝ) + C2.gfun n) := by
          rw [← Real.rpow_natCast]
          have : (2 : ℝ) ^ (n : ℝ) ≤ 2 ^ ((n : ℝ) + C2.gfun n) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          have hp : (0 : ℝ) ≤ 2 ^ ((n : ℝ) + C2.gfun n) := by positivity
          nlinarith
        have hpos : (0 : ℝ) ≤ 2 ^ ((n : ℝ) + C2.gfun n) := by positivity
        have hKcpos : (0 : ℝ) ≤ Kc * 2 ^ ((n : ℝ) + C2.gfun n) := by positivity
        calc (∑ r ∈ Finset.Icc 1 R, (I.searchBoundedSteps e (I.Ucand e r) δ
              ((fun r i => Z (r, i) ω) r) : ℝ)) + 2 ^ n
            ≤ ((R : ℝ) + 1) * (Kc * 2 ^ ((n : ℝ) + C2.gfun n)) := by nlinarith
          _ ≤ ((n : ℝ) + 1) * ((7 / δ ^ 2) * 2 ^ ((n : ℝ) + C2.gfun n)) := by
              apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hKc7 hpos) hKcpos
                (by positivity)
          _ = 2 ^ ((n : ℝ) + C2.gfun n + Real.logb 2 ((n : ℝ) + 1) + Real.logb 2 7) / δ ^ 2 := by
              rw [← hconv]
              ring
          _ ≤ 2 ^ ((1 - I.cU e Hm) * n + (C2.gfun n + Real.logb 2 ((n : ℝ) + 1) +
                Real.logb 2 7 + C3.Lfun n + Cη)) / δ ^ 2 := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              apply Real.rpow_le_rpow_of_exponent_le one_le_two
              nlinarith
    rw [hev, probReal_univ]
    linarith
  · have hUdec : ∀ r, 1 ≤ r → r < R → I.Ucand e (r + 1) < I.Ucand e r := by
      intro r _ _
      rw [hUc, hUc]
      apply div_lt_div_of_pos_right _ hB
      push_cast
      linarith
    have key := theorem_C_1 (fun y => I.H y = Hm) Hm R (fun r => I.Ucand e r) hUdec rstar hrpos
      hrR (fun r hr _ => hlt r hr) (hge rstar le_rfl) δ P
      (fun r ω => I.searchBounded e (I.Ucand e r) δ (fun i => Z (r, i) ω))
      (fun r ω => (I.searchBoundedSteps e (I.Ucand e r) δ (fun i => Z (r, i) ω) : ℝ≥0∞))
      (fun U => ENNReal.ofReal (Kc * 2 ^ ((1 - I.cU e U) * n + C2.gfun n)))
      (fun r hr1 hrR' hlt' ω => (hC2 r hr1 hrR').2.1 hlt' _)
      (fun r hr1 hrR' hge' => (hC2 r hr1 hrR').1 hge')
      (fun r hr1 hrR' ω => by
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal ((hC2 r hr1 hrR').2.2 _))
      (fun r r' hr1 hrr' hr'R => by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply Real.rpow_le_rpow_of_exponent_le one_le_two
        have hab : |I.Ucand e r| ≤ |I.Ucand e r'| := by
          rw [habsU, habsU]
          gcongr
        have hW' : |I.Ucand e r'| ≤ I.W := by
          have := hrange r' (le_trans hr1 hrr') hr'R
          rw [abs_of_neg this.2]
          linarith
        have := C3.cU_mono I hm e (I.Ucand e r) (I.Ucand e r') he0 he1 hab hW'
        nlinarith)
    set Us := I.Ucand e rstar with hUs
    have hUs_abs : |Us| = rstar / B := habsU rstar
    have hUs_le : |Us| ≤ |Hm| := by
      rw [hUs_abs, div_le_iff₀ hB]
      linarith
    have hUs_gt : |Hm| - 1 / B ≤ |Us| := by
      rw [hUs_abs]
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hB]
      linarith
    have hloss : I.cU e Hm * n ≤ I.cU e Us * n + (C3.Lfun n + Cη) := by
      have hL := C3.Lfun_nonneg n
      rcases min_cases (I.cBall e Us) (I.cTail e Us) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · have hcU : I.cU e Us = I.cBall e Us := hmin
        set θH := e * |Hm| / (I.LambdaMax * I.Sigma) with hθH
        set θs := e * |Us| / (I.LambdaMax * I.Sigma) with hθs
        have hθs0 : 0 ≤ θs := by positivity
        have hθsH : θs ≤ θH := by
          rw [hθs, hθH]
          gcongr
        have hθH1 : θH ≤ 1 := by
          rw [hθH, div_le_one (by positivity)]
          have e1 : e * |Hm| ≤ 1 * |Hm| := mul_le_mul_of_nonneg_right he1.le (abs_nonneg _)
          linarith
        have hdiff : θH - θs ≤ 2 / n := by
          have h1 : |Hm| - |Us| ≤ 1 / B := by linarith
          have hΛS : 0 < I.LambdaMax * I.Sigma := by positivity
          have e1 : θH - θs = e * (|Hm| - |Us|) / (I.LambdaMax * I.Sigma) := by
            rw [hθH, hθs]
            ring
          have e2 : e * (1 / B) / (I.LambdaMax * I.Sigma) = 2 / n := by
            rw [hBe]
            field_simp
          rw [e1, ← e2]
          apply div_le_div_of_nonneg_right _ hΛS.le
          exact mul_le_mul_of_nonneg_left h1 he0.le
        have hsub := C3.binEntropy_subadd θH θs hθs0 hθsH hθH1
        have hsubh : h θH ≤ h θs + h (θH - θs) := by
          unfold h
          rw [← add_div]
          exact div_le_div_of_nonneg_right hsub hl2.le
        have hn := C3.n_h_le n hnpos (θH - θs) (by linarith) hdiff
        have hB1 : I.cBall e Hm = h θH / 2 := rfl
        have hB2 : I.cBall e Us = h θs / 2 := rfl
        have h4 : I.cU e Hm * n ≤ I.cBall e Hm * n :=
          mul_le_mul_of_nonneg_right hcU_Hm_le hnR.le
        rw [hcU, hB2]
        rw [hB1] at h4
        nlinarith
      · have hcU : I.cU e Us = I.cTail e Us := hmin
        have hcT : I.cU e Hm ≤ I.cTail e Hm := min_le_right _ _
        have h4 : I.cU e Hm * n ≤ I.cTail e Hm * n := mul_le_mul_of_nonneg_right hcT hnR.le
        have htail : (I.cTail e Hm - I.cTail e Us) * n ≤ Cη := by
          unfold WCSP.cTail
          set K := 2 * (1 - e) ^ 2 / Real.log 2 * (1 / (I.LambdaMax ^ 2 * I.D)) with hK
          have hK0 : 0 ≤ K := by positivity
          have hsq : (|Hm| / I.Sigma) ^ 2 - (|Us| / I.Sigma) ^ 2
              ≤ (1 / B) * (2 * I.W) / I.Sigma ^ 2 := by
            rw [div_pow, div_pow, ← sub_div]
            apply div_le_div_of_nonneg_right _ (sq_nonneg _)
            have h1 : |Hm| - |Us| ≤ 1 / B := by linarith
            have h2 : |Hm| + |Us| ≤ 2 * I.W := by linarith
            have h5 : 0 ≤ |Hm| + |Us| := by positivity
            calc |Hm| ^ 2 - |Us| ^ 2 = (|Hm| - |Us|) * (|Hm| + |Us|) := by ring
              _ ≤ (1 / B) * (2 * I.W) := mul_le_mul h1 h2 h5 (by positivity)
          have hbound : K * ((1 / B) * (2 * I.W) / I.Sigma ^ 2) * n ≤ Cη := by
            rw [hK, hCη, hBe]
            have e1 : 2 * (1 - e) ^ 2 / Real.log 2 * (1 / (I.LambdaMax ^ 2 * I.D)) *
                (1 / (e * n / (2 * I.LambdaMax * I.Sigma)) * (2 * I.W) / I.Sigma ^ 2) * n
                = 8 * (1 - e) ^ 2 * I.W / (Real.log 2 * I.LambdaMax * I.D * e * I.Sigma) := by
              field_simp
              ring
            rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
            have h1 : 2 * I.W ≤ I.LambdaMax * I.Sigma := hLS
            have h2 : 8 * (1 - e) ^ 2 * I.W * (e * Real.log 2)
                ≤ 4 * (1 - e) ^ 2 * (I.LambdaMax * I.Sigma) * (e * Real.log 2) := by
              have : 0 ≤ (1 - e) ^ 2 * (e * Real.log 2) := by positivity
              nlinarith
            have h3 : 4 * (1 - e) ^ 2 * (I.LambdaMax * I.Sigma) * (e * Real.log 2)
                ≤ 4 * (1 - e) ^ 2 * (Real.log 2 * I.LambdaMax * I.D * e * I.Sigma) := by
              have : 0 ≤ 4 * (1 - e) ^ 2 * (I.LambdaMax * I.Sigma) * (e * Real.log 2) := by
                positivity
              nlinarith
            have he' : e = 1 / 2 := rfl
            rw [he'] at h2 h3 ⊢
            linarith
          have h6 : K * (|Hm| / I.Sigma) ^ 2 - K * (|Us| / I.Sigma) ^ 2
              ≤ K * ((1 / B) * (2 * I.W) / I.Sigma ^ 2) := by
            rw [← mul_sub]
            exact mul_le_mul_of_nonneg_left hsq hK0
          nlinarith
        rw [hcU]
        nlinarith
    refine le_trans (le_refl _) (key.trans (measureReal_mono ?_))
    intro ω hω
    obtain ⟨hst, ⟨y, hy, hsol⟩, hcost⟩ := hω
    have hls : I.loopStage e δ (fun r i => Z (r, i) ω) = some rstar := hst
    simp only [Set.mem_setOf_eq]
    refine ⟨⟨y, ?_, hsol⟩, ?_⟩
    · unfold WCSP.loopOutput
      rw [hls]
      have hdo : descOutput R (fun r => I.searchBounded e (I.Ucand e r) δ
          (fun i => Z (r, i) ω)) = I.searchBounded e (I.Ucand e rstar) δ
          (fun i => Z (rstar, i) ω) := by
        unfold descOutput
        rw [hst]
        rfl
      show I.searchBounded e (I.Ucand e rstar) δ (fun i => Z (rstar, i) ω) = some y
      rw [← hdo]
      exact hy
    · unfold WCSP.loopSteps
      rw [if_neg (by rw [hls]; simp), add_zero]
      have hcastE : ((descCost (I.Rη e) (fun r => I.searchBounded e (I.Ucand e r) δ
          ((fun r i => Z (r, i) ω) r)) (fun r => I.searchBoundedSteps e (I.Ucand e r) δ
          ((fun r i => Z (r, i) ω) r)) : ℕ) : ℝ≥0∞) =
          descCost R (fun r => I.searchBounded e (I.Ucand e r) δ (fun i => Z (r, i) ω))
            (fun r => (I.searchBoundedSteps e (I.Ucand e r) δ (fun i => Z (r, i) ω) :
              ℝ≥0∞)) := by
        unfold descCost
        push_cast
        rfl
      have h1 := hcastE ▸ hcost
      have hfin : (R : ℝ≥0∞) * ENNReal.ofReal (Kc * 2 ^ ((1 - I.cU e Us) * n + C2.gfun n)) ≠ ⊤ :=
        ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
      have h2' := ENNReal.toReal_mono hfin h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast,
        ENNReal.toReal_natCast] at h2'
      refine h2'.trans ?_
      have hpos : (0 : ℝ) ≤ 2 ^ ((1 - I.cU e Us) * n + C2.gfun n) := by positivity
      have hKcpos : (0 : ℝ) ≤ Kc * 2 ^ ((1 - I.cU e Us) * n + C2.gfun n) := by positivity
      calc (R : ℝ) * (Kc * 2 ^ ((1 - I.cU e Us) * n + C2.gfun n))
          ≤ ((n : ℝ) + 1) * ((7 / δ ^ 2) * 2 ^ ((1 - I.cU e Us) * n + C2.gfun n)) := by
            apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hKc7 hpos) hKcpos
              (by positivity)
        _ = 2 ^ ((1 - I.cU e Us) * n + C2.gfun n + Real.logb 2 ((n : ℝ) + 1) +
              Real.logb 2 7) / δ ^ 2 := by
            rw [← hconv]
            ring
        _ ≤ 2 ^ ((1 - I.cU e Hm) * n + (C2.gfun n + Real.logb 2 ((n : ℝ) + 1) +
              Real.logb 2 7 + C3.Lfun n + Cη)) / δ ^ 2 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            apply Real.rpow_le_rpow_of_exponent_le one_le_two
            nlinarith


set_option maxHeartbeats 1000000 in
lemma ineq_a (n : ℕ) (I : WCSP n k) (hm : 0 < I.m) :
    1 / (2 * Real.log 2) * (1 / (I.LambdaMax ^ 2 * k ^ 2 * I.D)) * (|Hmin I.H| / I.W) ^ 2
      ≤ I.c (1 / 2) := by
  classical
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set Cη : ℝ := 4 * (1 - (1 / 2 : ℝ)) ^ 2 / ((1 / 2 : ℝ) * Real.log 2) with hCη
  have hCη0 : 0 ≤ Cη := by positivity
  have hnpos := C2.n_pos I hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hΛ1 := C2.LambdaMax_ge_one I hm
  have hS := C2.Sigma_pos I hm
  have hD1 := C2.D_ge_one I hm
  have hLS := C2.LSigma_ge I
  have hW0 := C2.W_nonneg I
  have hWpos : 0 < I.W := by
    unfold WCSP.W
    exact Finset.sum_pos (fun j _ => by exact_mod_cast I.w_pos j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set Hm := Hmin I.H with hHm
  have hHm0 : Hm ≤ 0 := T35.Hmin_nonpos I
  have habs : |Hm| ≤ I.W := C3.absHmin_le I
  have hc_eq : I.c (1 / 2) = I.cU (1 / 2) Hm := by
    unfold WCSP.c WCSP.cU WCSP.gamma WCSP.cTail WCSP.theta WCSP.cBall
    rw [min_comm]
  -- `Σ ≤ k W` and `Λ k ≥ 2`, `Λ ≤ 2^k`
  have hSk : I.Sigma ≤ k * I.W := by
    rw [C2.sigma_eq, WCSP.W, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hw : (0 : ℝ) < I.w j := by exact_mod_cast I.w_pos j
    have hk : (I.arity j : ℝ) ≤ k := by exact_mod_cast I.arity_le j
    nlinarith
  have hΛk : 2 ≤ I.LambdaMax * k := by
    have h1 := C2.Lambda_mul_arity I ⟨0, hm⟩
    have h2 := C2.Lambda_le_max I ⟨0, hm⟩
    have hk : (I.arity ⟨0, hm⟩ : ℝ) ≤ k := by exact_mod_cast I.arity_le _
    have h0 : 0 ≤ I.Lambda ⟨0, hm⟩ := T35.Lambda_nonneg I _
    have h3 : I.Lambda ⟨0, hm⟩ * I.arity ⟨0, hm⟩ ≤ I.LambdaMax * k :=
      mul_le_mul h2 hk (Nat.cast_nonneg _) (by linarith)
    linarith
  have hkpos : (0 : ℝ) < k := by
    have h1 := C2.arity_pos I ⟨0, hm⟩
    have h2 := I.arity_le ⟨0, hm⟩
    have : 0 < k := by unfold WCSP.arity at h1; omega
    exact_mod_cast this
  have hΛ2k : I.LambdaMax ≤ 2 ^ k := by
    haveI : Nonempty (Fin I.m) := ⟨⟨0, hm⟩⟩
    apply ciSup_le
    intro j
    unfold WCSP.Lambda
    have hs : (I.numSat j : ℝ) < 2 ^ I.arity j := by exact_mod_cast T35.numSat_lt I j
    have hs1 : (1 : ℝ) ≤ I.numSat j := by exact_mod_cast C2.numSat_pos I j
    have hk : (2 : ℝ) ^ I.arity j ≤ 2 ^ k := pow_le_pow_right₀ one_le_two (I.arity_le j)
    rw [div_le_iff₀ (by linarith)]
    have : (1 : ℝ) ≤ 2 ^ I.arity j - I.numSat j := by
      have h1 : (I.numSat j : ℝ) + 1 ≤ 2 ^ I.arity j := by
        have := T35.numSat_lt I j
        exact_mod_cast this
      linarith
    nlinarith
  rw [hc_eq]
  unfold WCSP.cU
  apply le_min
  · -- the ball term: `h(θ)/2 ≥ θ`
    unfold WCSP.cBall
    set θ := 1 / 2 * |Hm| / (I.LambdaMax * I.Sigma) with hθ
    have hθ0 : 0 ≤ θ := by positivity
    have hθ12 : θ ≤ 1 / 2 := by
      rw [hθ, div_le_iff₀ (by positivity)]
      nlinarith
    have hhθ : 2 * θ ≤ h θ := by
      have hc := Real.strictConcave_binEntropy.concaveOn
      have hcc := hc.2 (show (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
        (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_refl 0, zero_le_one⟩)
        (show 0 ≤ 2 * θ by positivity) (show 0 ≤ 1 - 2 * θ by linarith) (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, Real.binEntropy_zero] at hcc
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv] at hcc
      have e1 : 2 * θ * 2⁻¹ = θ := by ring
      rw [e1] at hcc
      unfold h
      rw [le_div_iff₀ hl2]
      linarith
    -- θ ≥ |H|/(2 Λ k W) ≥ the target
    have hθk : |Hm| / (2 * I.LambdaMax * k * I.W) ≤ θ := by
      rw [hθ]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : I.Sigma ≤ k * I.W := hSk
      have h0 : 0 ≤ |Hm| := abs_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg h0 (by linarith : (0:ℝ) ≤ I.LambdaMax))]
    have htarget : 1 / (2 * Real.log 2) * (1 / (I.LambdaMax ^ 2 * k ^ 2 * I.D)) * (|Hm| / I.W) ^ 2
        ≤ |Hm| / (2 * I.LambdaMax * k * I.W) := by
      have hx : |Hm| / I.W ≤ 1 := by rw [div_le_one hWpos]; exact habs
      have hx0 : 0 ≤ |Hm| / I.W := by positivity
      have e1 : 1 / (2 * Real.log 2) * (1 / (I.LambdaMax ^ 2 * k ^ 2 * I.D)) * (|Hm| / I.W) ^ 2
          = (|Hm| / I.W) * ((|Hm| / I.W) / (2 * Real.log 2 * I.LambdaMax ^ 2 * k ^ 2 * I.D)) := by
        field_simp
      have e2 : |Hm| / (2 * I.LambdaMax * k * I.W) = (|Hm| / I.W) * (1 / (2 * I.LambdaMax * k)) := by
        field_simp
      rw [e1, e2]
      apply mul_le_mul_of_nonneg_left _ hx0
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      -- |H|/W · (2Λk) ≤ 2 ln2 Λ² k² D
      have hl2' := Real.log_two_gt_d9
      have h1 : (|Hm| / I.W) * (2 * I.LambdaMax * k) ≤ 2 * I.LambdaMax * k := by
        have : 0 ≤ 2 * I.LambdaMax * k := by positivity
        nlinarith
      have h2 : 2 * I.LambdaMax * k ≤ 2 * Real.log 2 * I.LambdaMax ^ 2 * k ^ 2 * I.D := by
        have hΛk2 : 2 ≤ I.LambdaMax * k := hΛk
        have : 1 ≤ Real.log 2 * (I.LambdaMax * k) * I.D := by
          have hlhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by norm_num at hl2' ⊢; linarith
          have p1 : (1 / 2 : ℝ) * 2 ≤ Real.log 2 * (I.LambdaMax * k) :=
            mul_le_mul hlhalf hΛk2 (by norm_num) hl2.le
          have p2 : (1 : ℝ) * 1 ≤ Real.log 2 * (I.LambdaMax * k) * I.D :=
            mul_le_mul (by linarith) hD1 zero_le_one (by linarith)
          linarith
        have hΛkpos : 0 ≤ I.LambdaMax * k := by linarith
        nlinarith
      linarith
    linarith
  · -- the tail term
    unfold WCSP.cTail
    have key : (|Hm| / (k * I.W)) ^ 2 ≤ (|Hm| / I.Sigma) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (abs_nonneg _) hS hSk) 2
    have e3 : 1 / (2 * Real.log 2) * (1 / (I.LambdaMax ^ 2 * k ^ 2 * I.D)) * (|Hm| / I.W) ^ 2
        = 2 * (1 - 1 / 2 : ℝ) ^ 2 / Real.log 2 * (1 / (I.LambdaMax ^ 2 * I.D)) *
          (|Hm| / (k * I.W)) ^ 2 := by
      field_simp
      ring
    rw [e3]
    exact mul_le_mul_of_nonneg_left key (by positivity)

set_option maxHeartbeats 1000000 in
lemma ineq_b (n : ℕ) (I : WCSP n k) (hm : 0 < I.m) :
    1 / (2 * Real.log 2) * (1 / (2 ^ (2 * k) * k ^ 2 * I.D)) * (|Hmin I.H| / I.W) ^ 2
      ≤ 1 / (2 * Real.log 2) * (1 / (I.LambdaMax ^ 2 * k ^ 2 * I.D)) *
          (|Hmin I.H| / I.W) ^ 2 := by
  classical
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set Cη : ℝ := 4 * (1 - (1 / 2 : ℝ)) ^ 2 / ((1 / 2 : ℝ) * Real.log 2) with hCη
  have hCη0 : 0 ≤ Cη := by positivity
  have hnpos := C2.n_pos I hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hΛ1 := C2.LambdaMax_ge_one I hm
  have hS := C2.Sigma_pos I hm
  have hD1 := C2.D_ge_one I hm
  have hLS := C2.LSigma_ge I
  have hW0 := C2.W_nonneg I
  have hWpos : 0 < I.W := by
    unfold WCSP.W
    exact Finset.sum_pos (fun j _ => by exact_mod_cast I.w_pos j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set Hm := Hmin I.H with hHm
  have hHm0 : Hm ≤ 0 := T35.Hmin_nonpos I
  have habs : |Hm| ≤ I.W := C3.absHmin_le I
  have hc_eq : I.c (1 / 2) = I.cU (1 / 2) Hm := by
    unfold WCSP.c WCSP.cU WCSP.gamma WCSP.cTail WCSP.theta WCSP.cBall
    rw [min_comm]
  -- `Σ ≤ k W` and `Λ k ≥ 2`, `Λ ≤ 2^k`
  have hSk : I.Sigma ≤ k * I.W := by
    rw [C2.sigma_eq, WCSP.W, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hw : (0 : ℝ) < I.w j := by exact_mod_cast I.w_pos j
    have hk : (I.arity j : ℝ) ≤ k := by exact_mod_cast I.arity_le j
    nlinarith
  have hΛk : 2 ≤ I.LambdaMax * k := by
    have h1 := C2.Lambda_mul_arity I ⟨0, hm⟩
    have h2 := C2.Lambda_le_max I ⟨0, hm⟩
    have hk : (I.arity ⟨0, hm⟩ : ℝ) ≤ k := by exact_mod_cast I.arity_le _
    have h0 : 0 ≤ I.Lambda ⟨0, hm⟩ := T35.Lambda_nonneg I _
    have h3 : I.Lambda ⟨0, hm⟩ * I.arity ⟨0, hm⟩ ≤ I.LambdaMax * k :=
      mul_le_mul h2 hk (Nat.cast_nonneg _) (by linarith)
    linarith
  have hkpos : (0 : ℝ) < k := by
    have h1 := C2.arity_pos I ⟨0, hm⟩
    have h2 := I.arity_le ⟨0, hm⟩
    have : 0 < k := by unfold WCSP.arity at h1; omega
    exact_mod_cast this
  have hΛ2k : I.LambdaMax ≤ 2 ^ k := by
    haveI : Nonempty (Fin I.m) := ⟨⟨0, hm⟩⟩
    apply ciSup_le
    intro j
    unfold WCSP.Lambda
    have hs : (I.numSat j : ℝ) < 2 ^ I.arity j := by exact_mod_cast T35.numSat_lt I j
    have hs1 : (1 : ℝ) ≤ I.numSat j := by exact_mod_cast C2.numSat_pos I j
    have hk : (2 : ℝ) ^ I.arity j ≤ 2 ^ k := pow_le_pow_right₀ one_le_two (I.arity_le j)
    rw [div_le_iff₀ (by linarith)]
    have : (1 : ℝ) ≤ 2 ^ I.arity j - I.numSat j := by
      have h1 : (I.numSat j : ℝ) + 1 ≤ 2 ^ I.arity j := by
        have := T35.numSat_lt I j
        exact_mod_cast this
      linarith
    nlinarith
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply one_div_le_one_div_of_le (by positivity)
  have h1 : I.LambdaMax ^ 2 ≤ (2 : ℝ) ^ (2 * k) := by
    rw [pow_mul]
    have : (0 : ℝ) ≤ I.LambdaMax := by linarith
    calc I.LambdaMax ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ this hΛ2k 2
      _ = (2 ^ 2) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
  have : 0 ≤ (k : ℝ) ^ 2 * I.D := by positivity
  nlinarith


end C47

set_option maxHeartbeats 1000000 in
/-- **Corollary 4.7** (Explicit consequence for weighted MAX-k-CSP), arXiv:2604.12131v1,
p. 21 (PDF 23).

Fix `k`. There is `f = o(n)` such that for every weighted MAX-k-CSP instance with `m ≥ 1`
constraints on `n` variables:
* for every failure probability `δ ∈ (0, 1/2)`, the algorithm of Theorem C.3 at `η = 1/2` with
  `SearchBounded(·, δ)` (which does not read `H_min`) outputs an optimum assignment within
  `2^{(1−c)n + f(n)}/δ²` steps with probability at least `1 − δ`, where `c` is the exponent of
  Theorem 4.5 at `η = 1/2`;
* `c ≥ (1/(2 ln 2)) · (1/(Λ_max² k² D)) · (|H_min|/W)²`;
* `(1/(2 ln 2)) · (1/(Λ_max² k² D)) · (|H_min|/W)² ≥ (1/(2 ln 2)) · (1/(2^{2k} k² D)) · (|H_min|/W)²`. -/
theorem solution (k : ℕ) :
    ∃ f : ℕ → ℝ, IsLittleON f ∧
      ∀ (n : ℕ) (I : WCSP n k), 0 < I.m →
        (∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
          ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (Z : ℕ × ℕ → Ω → Cube n), IsUniformSource P Z →
            1 - δ ≤ P.real {ω |
              (∃ y, I.loopOutput (1 / 2) δ (fun r i => Z (r, i) ω) = some y ∧
                I.H y = Hmin I.H) ∧
              (I.loopSteps (1 / 2) δ (fun r i => Z (r, i) ω) : ℝ)
                ≤ 2 ^ ((1 - I.c (1 / 2)) * n + f n) / δ ^ 2}) ∧
        1 / (2 * Real.log 2) * (1 / (I.LambdaMax ^ 2 * k ^ 2 * I.D)) * (|Hmin I.H| / I.W) ^ 2
          ≤ I.c (1 / 2) ∧
        1 / (2 * Real.log 2) * (1 / (2 ^ (2 * k) * k ^ 2 * I.D)) * (|Hmin I.H| / I.W) ^ 2
          ≤ 1 / (2 * Real.log 2) * (1 / (I.LambdaMax ^ 2 * k ^ 2 * I.D)) *
              (|Hmin I.H| / I.W) ^ 2 := by
  classical
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set Cη : ℝ := 4 * (1 - (1 / 2 : ℝ)) ^ 2 / ((1 / 2 : ℝ) * Real.log 2) with hCη
  have hCη0 : 0 ≤ Cη := by positivity
  refine ⟨fun n => C2.gfun n + Real.logb 2 ((n : ℝ) + 1) + Real.logb 2 7 + C3.Lfun n + Cη,
    ?_, ?_⟩
  · have hg := C2.gfun_littleO
    unfold IsLittleON at hg ⊢
    have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
      have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      refine (h.comp hn).congr fun n => ?_
      simp only [Function.comp, pow_one]
      congr 1
      ring
    have hb : Tendsto (fun n : ℕ => Real.logb 2 ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
      have h := hlog.const_mul (1 / Real.log 2)
      simp only [mul_zero] at h
      refine h.congr fun n => ?_
      rw [Real.logb]
      ring
    have hc : Tendsto (fun n : ℕ => C3.Lfun n / n) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have h := ((h3.add hlog).const_mul (1 / Real.log 2)).add (h3.const_mul 2)
      simp only [add_zero, mul_zero] at h
      refine h.congr fun n => ?_
      unfold C3.Lfun
      ring
    have h7 : Tendsto (fun n : ℕ => Real.logb 2 7 / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have hd : Tendsto (fun n : ℕ => Cη / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    have h := (((hg.add hb).add h7).add hc).add hd
    simp only [add_zero] at h
    refine h.congr fun n => ?_
    simp only [add_div]
  intro n I hm
  exact ⟨fun δ hδ0 hδ1 Ω _ P _ Z hZ => C47.alg n I hm δ hδ0 hδ1 P Z hZ, C47.ineq_a n I hm,
    C47.ineq_b n I hm⟩
