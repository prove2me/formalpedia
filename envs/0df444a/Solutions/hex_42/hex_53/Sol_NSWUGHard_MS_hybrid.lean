-- Prove2me | solution 1 for NSWUGHard.MS.hybrid
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:00:46.457936+00:00
-- url     : https://prove2.me/submissions/1808a058-5661-4085-99b7-67972530544b

import Mathlib
import Definitions.hex_b9.hex_e8.Def_NSWUGHard_MS

noncomputable section
open Classical
open scoped BigOperators

namespace NSWUGHard.MS.Hybrid_pf
open NSWUGHard NSWUGHard.MS Finset

abbrev Col := Fin 4 → Fin 3

/-- Functional form of "balanced + pairwise uniform" for a column law. -/
structure GoodLaw (P : Col → ℝ) : Prop where
  nonneg : ∀ c, 0 ≤ P c
  sum1 : ∑ c, P c = 1
  single : ∀ (i : Fin 4) (φ : Fin 3 → ℝ), ∑ c, P c * φ (c i) = (∑ s, φ s) / 3
  pair : ∀ (i j : Fin 4), i ≠ j → ∀ (φ ψ : Fin 3 → ℝ),
    ∑ c, P c * (φ (c i) * ψ (c j)) = (∑ s, φ s) * (∑ t, ψ t) / 9

lemma goodLaw_of_pair (P : Col → ℝ) (h0 : ∀ c, 0 ≤ P c) (h1 : ∑ c, P c = 1)
    (hp : ∀ (i j : Fin 4), i ≠ j → ∀ (φ ψ : Fin 3 → ℝ),
      ∑ c, P c * (φ (c i) * ψ (c j)) = (∑ s, φ s) * (∑ t, ψ t) / 9) : GoodLaw P := by
  refine ⟨h0, h1, ?_, hp⟩
  intro i φ
  have hj : i ≠ (if i = 0 then 1 else 0) := by
    split_ifs with h
    · subst h; decide
    · exact h
  have := hp i _ hj φ (fun _ => 1)
  simp only [mul_one] at this
  rw [this]
  simp
  ring

lemma goodLaw_nu (ν : Col → ℝ) (hν0 : ∀ w, 0 ≤ ν w) (hν1 : ∑ w, ν w = 1)
    (hνp : ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ → ∀ s t : Fin 3,
      ∑ w ∈ Finset.univ.filter (fun w : Fin 4 → Fin 3 => w j₁ = s ∧ w j₂ = t), ν w = 1 / 9) :
    GoodLaw ν := by
  refine goodLaw_of_pair ν hν0 hν1 ?_
  intro i j hij φ ψ
  have hexp : ∀ c : Col, φ (c i) * ψ (c j) =
      ∑ s, ∑ t, if (c i = s ∧ c j = t) then φ s * ψ t else 0 := by
    intro c
    simp [ite_and, Finset.sum_ite_eq]
  calc ∑ c, ν c * (φ (c i) * ψ (c j))
      = ∑ s, ∑ t, φ s * ψ t *
          (∑ c ∈ Finset.univ.filter (fun w : Fin 4 → Fin 3 => w i = s ∧ w j = t), ν c) := by
        simp_rw [hexp, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs <;> ring
    _ = (∑ s, φ s) * (∑ t, ψ t) / 9 := by
        simp_rw [hνp i j hij, Finset.sum_mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
        ring

lemma sum_prod_univ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (g : ι → κ → ℝ) :
    ∑ x : ι → κ, ∏ i, g i (x i) = ∏ i, ∑ j, g i j := by
  have := Finset.sum_prod_piFinset (Finset.univ : Finset κ) g
  rwa [Fintype.piFinset_univ] at this

lemma abs4 (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  have s1 := abs_add_le (a + b + c) d
  have s2 := abs_add_le (a + b) c
  have s3 := abs_add_le a b
  linarith

lemma goodLaw_mu : GoodLaw (fun _ : Col => (1 / 81 : ℝ)) := by
  refine goodLaw_of_pair _ (fun _ => by norm_num) ?_ ?_
  · simp [Finset.sum_const]
  · intro i j hij φ ψ
    let F : Fin 4 → Fin 3 → ℝ := fun m => if m = i then φ else if m = j then ψ else fun _ => 1
    have key : ∀ c : Col, φ (c i) * ψ (c j) = ∏ m, F m (c m) := by
      intro c
      fin_cases i <;> fin_cases j <;> simp_all [F, Fin.prod_univ_four] <;> ring
    have hprod : ∏ m, (∑ t, F m t) = (∑ s, φ s) * (∑ t, ψ t) * 9 := by
      fin_cases i <;> fin_cases j <;> simp_all [F, Fin.prod_univ_four] <;> ring
    simp_rw [key]
    rw [← Finset.mul_sum, sum_prod_univ, hprod]
    ring

/-! ### Expectations under product column laws -/

def E {R : ℕ} (P : Fin R → Col → ℝ) (F : (Fin R → Col) → ℝ) : ℝ :=
  ∑ W, (∏ i, P i (W i)) * F W

def row {R : ℕ} (W : Fin R → Col) (j : Fin 4) : Cube 2 R := fun i => W i j

lemma rowExp {R : ℕ} (P : Fin R → Col → ℝ) (hP : ∀ i, GoodLaw (P i)) (j : Fin 4)
    (F : Cube 2 R → ℝ) :
    ∑ W : Fin R → Col, (∏ i, P i (W i)) * F (row W j) = cubeExp F := by
  have hF : ∀ W : Fin R → Col, F (row W j) =
      ∑ y : Cube 2 R, (∏ i, if W i j = y i then (1 : ℝ) else 0) * F y := by
    intro W
    rw [Finset.sum_eq_single (row W j)]
    · simp [row]
    · intro y _ hy
      have : ∃ i, ¬ W i j = y i := by
        by_contra hc
        push_neg at hc
        exact hy (funext fun i => (hc i).symm)
      obtain ⟨i, hi⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)]
      simp
    · simp
  have hcol : ∀ (i : Fin R) (s : Fin 3),
      ∑ c : Col, P i c * (if c j = s then (1 : ℝ) else 0) = 1 / 3 := by
    intro i s
    have := (hP i).single j (fun t => if t = s then (1 : ℝ) else 0)
    rw [this]
    simp
  calc ∑ W : Fin R → Col, (∏ i, P i (W i)) * F (row W j)
      = ∑ y : Cube 2 R, F y * ∑ W : Fin R → Col,
          ∏ i, (P i (W i) * (if W i j = y i then (1 : ℝ) else 0)) := by
        simp_rw [hF, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun W _ => ?_
        rw [Finset.prod_mul_distrib]
        ring
    _ = ∑ y : Cube 2 R, F y * (1 / 3) ^ R := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [sum_prod_univ (fun i c => P i c * if c j = y i then (1 : ℝ) else 0)]
        simp_rw [hcol]
        simp
    _ = cubeExp F := by
        unfold cubeExp
        rw [← Finset.sum_mul]
        simp [Fintype.card_fun]
        ring

lemma allMu {R : ℕ} (g : Cube 2 R → ℝ) :
    ∑ W : Fin R → Col, (∏ i : Fin R, (fun _ : Col => (1 / 81 : ℝ)) (W i)) *
      ∏ j : Fin 4, g (fun i => W i j) = cubeExp g ^ 4 := by
  have h1 : ∑ W : Fin R → Col, ∏ j : Fin 4, g (fun i => W i j) = (∑ y, g y) ^ 4 := by
    rw [← Fintype.sum_equiv (Equiv.piComm (fun (_ : Fin R) (_ : Fin 4) => Fin 3)).symm
      (fun x : Fin 4 → Fin R → Fin 3 => ∏ j, g (x j))]
    · rw [sum_prod_univ]
      simp
    · intro x; rfl
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.mul_sum, h1]
  unfold cubeExp
  simp [Fintype.card_fun]
  rw [div_pow, ← pow_mul]
  have : (81 : ℝ) = 3 ^ 4 := by norm_num
  rw [this, ← pow_mul, mul_comm 4 R]
  field_simp

/-! ### Averaging over one column -/

lemma sum_update_fiber {R : ℕ} (k : Fin R) (F : (Fin R → Col) → ℝ) (c d : Col) :
    ∑ W ∈ Finset.univ.filter (fun W : Fin R → Col => W k = d), F (Function.update W k c) =
      ∑ W ∈ Finset.univ.filter (fun W : Fin R → Col => W k = c), F W := by
  refine Finset.sum_nbij' (fun W => Function.update W k c) (fun W => Function.update W k d)
    ?_ ?_ ?_ ?_ ?_
  · intro W _; simp
  · intro W _; simp
  · intro W hW
    simp at hW
    simp [Function.update_idem, ← hW]
  · intro W hW
    simp at hW
    simp [Function.update_idem, ← hW]
  · intro W _; rfl

lemma avg_update {R : ℕ} (k : Fin R) (F : (Fin R → Col) → ℝ) :
    ∑ W, F W = (1 / 81) * ∑ W : Fin R → Col, ∑ c : Col, F (Function.update W k c) := by
  rw [Finset.sum_comm]
  have hc : ∀ c : Col, ∑ W : Fin R → Col, F (Function.update W k c) =
      81 * ∑ W ∈ Finset.univ.filter (fun W : Fin R → Col => W k = c), F W := by
    intro c
    rw [← Finset.sum_fiberwise Finset.univ (fun W : Fin R → Col => W k)
      (fun W => F (Function.update W k c))]
    simp_rw [sum_update_fiber k F c]
    simp [Finset.sum_const]
  simp_rw [hc, ← Finset.mul_sum]
  rw [Finset.sum_fiberwise Finset.univ (fun W : Fin R → Col => W k) F]
  ring

lemma prod_update_split {R : ℕ} (P : Fin R → Col → ℝ) (k : Fin R) (ν' : Col → ℝ)
    (W : Fin R → Col) :
    ∏ i, (Function.update P k ν') i (W i) = ν' (W k) * ∏ i ∈ Finset.univ.erase k, P i (W i) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

lemma r_update {R : ℕ} (P : Fin R → Col → ℝ) (k : Fin R) (W : Fin R → Col) (c : Col) :
    ∏ i ∈ Finset.univ.erase k, P i (Function.update W k c i) =
      ∏ i ∈ Finset.univ.erase k, P i (W i) := by
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

lemma E_upd {R : ℕ} (P : Fin R → Col → ℝ) (k : Fin R) (ν' : Col → ℝ)
    (F : (Fin R → Col) → ℝ) :
    E (Function.update P k ν') F = (1 / 81) * ∑ W : Fin R → Col,
      (∏ i ∈ Finset.univ.erase k, P i (W i)) * ∑ c : Col, ν' c * F (Function.update W k c) := by
  unfold E
  rw [avg_update k]
  congr 1
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [prod_update_split, Function.update_self, r_update]
  ring

lemma row_update {R : ℕ} (W : Fin R → Col) (k : Fin R) (c : Col) (j : Fin 4) :
    row (Function.update W k c) j = Function.update (row W j) k (c j) := by
  funext i
  by_cases h : i = k
  · subst h; simp [row]
  · simp [row, Function.update_of_ne h]

lemma avgAt_update {R : ℕ} (k : Fin R) (g : Cube 2 R → ℝ) (y : Cube 2 R) (t : Fin 3) :
    avgAt k g (Function.update y k t) = avgAt k g y := by
  unfold avgAt
  simp [Function.update_idem]

/-! ### Column-k algebra -/

def rem (A : Fin 4 → ℝ) (φ : Fin 4 → Fin 3 → ℝ) (c : Col) : ℝ :=
  φ 0 (c 0) * φ 1 (c 1) * φ 2 (c 2) * (A 3 + φ 3 (c 3)) +
    φ 0 (c 0) * φ 1 (c 1) * φ 3 (c 3) * A 2 +
    φ 0 (c 0) * φ 2 (c 2) * φ 3 (c 3) * A 1 +
    φ 1 (c 1) * φ 2 (c 2) * φ 3 (c 3) * A 0

lemma colAvg (P : Col → ℝ) (hP : GoodLaw P) (A : Fin 4 → ℝ) (φ : Fin 4 → Fin 3 → ℝ)
    (hφ : ∀ j, ∑ s, φ j s = 0) :
    ∑ c, P c * ∏ j, (A j + φ j (c j)) = A 0 * A 1 * A 2 * A 3 + ∑ c, P c * rem A φ c := by
  have sg : ∀ j, ∑ c, P c * φ j (c j) = 0 := by
    intro j; rw [hP.single j (φ j), hφ]; simp
  have pr : ∀ i j, i ≠ j → ∑ c, P c * (φ i (c i) * φ j (c j)) = 0 := by
    intro i j hij; rw [hP.pair i j hij, hφ, hφ]; simp
  have h01 := pr 0 1 (by decide)
  have h02 := pr 0 2 (by decide)
  have h03 := pr 0 3 (by decide)
  have h12 := pr 1 2 (by decide)
  have h13 := pr 1 3 (by decide)
  have h23 := pr 2 3 (by decide)
  have s0 := sg 0
  have s1 := sg 1
  have s2 := sg 2
  have s3 := sg 3
  have hpt : ∀ c, P c * ∏ j, (A j + φ j (c j)) =
      A 0 * A 1 * A 2 * A 3 * P c + A 1 * A 2 * A 3 * (P c * φ 0 (c 0)) +
      A 0 * A 2 * A 3 * (P c * φ 1 (c 1)) + A 0 * A 1 * A 3 * (P c * φ 2 (c 2)) +
      A 0 * A 1 * A 2 * (P c * φ 3 (c 3)) +
      A 2 * A 3 * (P c * (φ 0 (c 0) * φ 1 (c 1))) + A 1 * A 3 * (P c * (φ 0 (c 0) * φ 2 (c 2))) +
      A 1 * A 2 * (P c * (φ 0 (c 0) * φ 3 (c 3))) + A 0 * A 3 * (P c * (φ 1 (c 1) * φ 2 (c 2))) +
      A 0 * A 2 * (P c * (φ 1 (c 1) * φ 3 (c 3))) + A 0 * A 1 * (P c * (φ 2 (c 2) * φ 3 (c 3))) +
      P c * rem A φ c := by
    intro c; simp only [Fin.prod_univ_four, rem]; ring
  rw [Finset.sum_congr rfl fun c _ => hpt c]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h01, h02, h03, h12, h13, h23, s0, s1, s2,
    s3, hP.sum1]
  ring

/-! ### Cauchy–Schwarz and the triple bound -/

lemma wcs {α : Type} [Fintype α] (ρ : α → ℝ) (hρ : ∀ W, 0 ≤ ρ W) (x y : α → ℝ) :
    ∑ W, ρ W * (|x W| * |y W|) ≤ √(∑ W, ρ W * x W ^ 2) * √(∑ W, ρ W * y W ^ 2) := by
  have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun W => √(ρ W) * |x W|)
    (fun W => √(ρ W) * |y W|)
  have e1 : ∀ W, √(ρ W) * |x W| * (√(ρ W) * |y W|) = ρ W * (|x W| * |y W|) := by
    intro W
    have := Real.mul_self_sqrt (hρ W)
    calc √(ρ W) * |x W| * (√(ρ W) * |y W|) = (√(ρ W) * √(ρ W)) * (|x W| * |y W|) := by ring
      _ = _ := by rw [this]
  have e2 : ∀ (z : α → ℝ) W, (√(ρ W) * |z W|) ^ 2 = ρ W * z W ^ 2 := by
    intro z W
    rw [mul_pow, Real.sq_sqrt (hρ W), sq_abs]
  simp only [e1, e2] at this
  exact this

lemma triple {R : ℕ} (ρ : (Fin R → Col) → ℝ) (hρ0 : ∀ W, 0 ≤ ρ W)
    (hrow : ∀ (j : Fin 4) (F : Cube 2 R → ℝ), ∑ W, ρ W * F (row W j) = cubeExp F)
    (b L H : Cube 2 R → ℝ) (hb : ∀ y, b y = L y + H y) (hb1 : ∀ y, |b y| ≤ 1)
    (ℓ h a : ℝ) (hℓ : 0 ≤ ℓ) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (hL : cubeExp (q := 2) (fun y => L y ^ 4) ≤ ℓ ^ 4)
    (hH : cubeExp (q := 2) (fun y => H y ^ 2) ≤ h ^ 2)
    (hA : cubeExp (q := 2) (fun y => b y ^ 2) ≤ a ^ 2) (j1 j2 j3 : Fin 4) :
    ∑ W, ρ W * |b (row W j1) * b (row W j2) * b (row W j3)| ≤ ℓ * a * √a + h * a := by
  have cubeExp_mono : ∀ f1 f2 : Cube 2 R → ℝ, (∀ y, f1 y ≤ f2 y) →
      cubeExp (q := 2) f1 ≤ cubeExp (q := 2) f2 := by
    intro f1 f2 hf
    unfold cubeExp
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hf y) (by positivity)
  have hb4 : cubeExp (q := 2) (fun y => b y ^ 4) ≤ a ^ 2 := by
    refine le_trans (cubeExp_mono _ _ fun y => ?_) hA
    have h1 := hb1 y
    have : b y ^ 2 ≤ 1 := by nlinarith [abs_nonneg (b y), sq_abs (b y)]
    nlinarith [sq_nonneg (b y)]
  -- pointwise bound
  have hpt : ∀ W, ρ W * |b (row W j1) * b (row W j2) * b (row W j3)| ≤
      ρ W * (|L (row W j1) * b (row W j2)| * |b (row W j3)|) +
        ρ W * (|H (row W j1)| * |b (row W j2)|) := by
    intro W
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hρ0 W)
    rw [hb (row W j1), abs_mul, abs_mul, abs_mul]
    have e1 := abs_add_le (L (row W j1)) (H (row W j1))
    have e3 := hb1 (row W j3)
    have : |L (row W j1) + H (row W j1)| * |b (row W j2)| * |b (row W j3)| ≤
        (|L (row W j1)| + |H (row W j1)|) * |b (row W j2)| * |b (row W j3)| := by
      gcongr
    calc _ ≤ _ := this
      _ = |L (row W j1)| * |b (row W j2)| * |b (row W j3)| +
          |H (row W j1)| * |b (row W j2)| * |b (row W j3)| := by ring
      _ ≤ |L (row W j1)| * |b (row W j2)| * |b (row W j3)| +
          |H (row W j1)| * |b (row W j2)| * 1 := by
        gcongr
      _ = _ := by ring
  refine le_trans (Finset.sum_le_sum fun W _ => hpt W) ?_
  rw [Finset.sum_add_distrib]
  -- first part
  have P1 : ∑ W, ρ W * (|L (row W j1) * b (row W j2)| * |b (row W j3)|) ≤ ℓ * a * √a := by
    refine le_trans (wcs ρ hρ0 (fun W => L (row W j1) * b (row W j2)) (fun W => b (row W j3)))
      ?_
    have q1 : ∑ W, ρ W * (L (row W j1) * b (row W j2)) ^ 2 ≤ ℓ ^ 2 * a := by
      have := wcs ρ hρ0 (fun W => L (row W j1) ^ 2) (fun W => b (row W j2) ^ 2)
      have e : ∀ W, ρ W * (|L (row W j1) ^ 2| * |b (row W j2) ^ 2|) =
          ρ W * (L (row W j1) * b (row W j2)) ^ 2 := by
        intro W; rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]; ring
      simp only [e] at this
      refine le_trans this ?_
      have eL : ∑ W, ρ W * (L (row W j1) ^ 2) ^ 2 = cubeExp (q := 2) (fun y => L y ^ 4) := by
        rw [← hrow j1 (fun y => L y ^ 4)]
        refine Finset.sum_congr rfl fun W _ => ?_; ring
      have eb : ∑ W, ρ W * (b (row W j2) ^ 2) ^ 2 = cubeExp (q := 2) (fun y => b y ^ 4) := by
        rw [← hrow j2 (fun y => b y ^ 4)]
        refine Finset.sum_congr rfl fun W _ => ?_; ring
      rw [eL, eb]
      have s1 : √(cubeExp (q := 2) (fun y => L y ^ 4)) ≤ ℓ ^ 2 := by
        rw [Real.sqrt_le_left (by positivity)]
        calc _ ≤ ℓ ^ 4 := hL
          _ = _ := by ring
      have s2 : √(cubeExp (q := 2) (fun y => b y ^ 4)) ≤ a := by
        rw [Real.sqrt_le_left ha]; exact hb4
      exact mul_le_mul s1 s2 (Real.sqrt_nonneg _) (by positivity)
    have q2 : ∑ W, ρ W * b (row W j3) ^ 2 ≤ a ^ 2 := by
      rw [hrow j3 (fun y => b y ^ 2)]; exact hA
    have r1 : √(∑ W, ρ W * (L (row W j1) * b (row W j2)) ^ 2) ≤ ℓ * √a := by
      calc _ ≤ √(ℓ ^ 2 * a) := Real.sqrt_le_sqrt q1
        _ = ℓ * √a := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hℓ]
    have r2 : √(∑ W, ρ W * b (row W j3) ^ 2) ≤ a := by
      calc _ ≤ √(a ^ 2) := Real.sqrt_le_sqrt q2
        _ = a := Real.sqrt_sq ha
    calc _ ≤ ℓ * √a * a := mul_le_mul r1 r2 (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have P2 : ∑ W, ρ W * (|H (row W j1)| * |b (row W j2)|) ≤ h * a := by
    refine le_trans (wcs ρ hρ0 (fun W => H (row W j1)) (fun W => b (row W j2))) ?_
    have r1 : √(∑ W, ρ W * H (row W j1) ^ 2) ≤ h := by
      rw [hrow j1 (fun y => H y ^ 2), Real.sqrt_le_left hh]; exact hH
    have r2 : √(∑ W, ρ W * b (row W j2) ^ 2) ≤ a := by
      rw [hrow j2 (fun y => b y ^ 2), Real.sqrt_le_left ha]; exact hA
    exact mul_le_mul r1 r2 (Real.sqrt_nonneg _) hh
  linarith

/-! ### One hybrid step -/

lemma step {R : ℕ} (P : Fin R → Col → ℝ) (hP : ∀ i, GoodLaw (P i)) (ν μ : Col → ℝ)
    (hν : GoodLaw ν) (hμ : GoodLaw μ) (g : Cube 2 R → ℝ) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1)
    (k : Fin R) (L H : Cube 2 R → ℝ) (hsplit : ∀ y, g y - avgAt k g y = L y + H y)
    (ℓ h a : ℝ) (hℓ : 0 ≤ ℓ) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (hL : cubeExp (q := 2) (fun y => L y ^ 4) ≤ ℓ ^ 4)
    (hH : cubeExp (q := 2) (fun y => H y ^ 2) ≤ h ^ 2)
    (hA : cubeExp (q := 2) (fun y => (g y - avgAt k g y) ^ 2) ≤ a ^ 2) :
    |E (Function.update P k ν) (fun W => ∏ j, g (row W j)) -
        E (Function.update P k μ) (fun W => ∏ j, g (row W j))| ≤
      8 * (ℓ * a * √a + h * a) := by
  set b : Cube 2 R → ℝ := fun y => g y - avgAt k g y with hbdef
  have avg01 : ∀ y, 0 ≤ avgAt k g y ∧ avgAt k g y ≤ 1 := by
    intro y
    unfold avgAt
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun t _ => (hg _).1) (by norm_num)
    · rw [div_le_one (by norm_num)]
      calc ∑ t : Fin (2 + 1), g (Function.update y k t) ≤ ∑ _t : Fin (2 + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun t _ => (hg _).2
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
  have hb1 : ∀ y, |b y| ≤ 1 := by
    intro y
    rw [abs_le]
    have := hg y; have := avg01 y
    constructor <;> simp only [hbdef] <;> linarith
  set T : (Fin R → Col) → ℝ := fun W =>
    |b (row W 0) * b (row W 1) * b (row W 2)| + |b (row W 0) * b (row W 1) * b (row W 3)| +
      |b (row W 0) * b (row W 2) * b (row W 3)| + |b (row W 1) * b (row W 2) * b (row W 3)|
    with hTdef
  -- column data
  let A : (Fin R → Col) → Fin 4 → ℝ := fun W j => avgAt k g (row W j)
  let φ : (Fin R → Col) → Fin 4 → Fin 3 → ℝ := fun W j s =>
    g (Function.update (row W j) k s) - avgAt k g (row W j)
  have hφ : ∀ W j, ∑ s, φ W j s = 0 := by
    intro W j
    simp only [φ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    unfold avgAt
    simp only [nsmul_eq_mul]
    field_simp
    simp
    try (right; norm_num)
  have hΦ : ∀ W c, ∏ j, g (row (Function.update W k c) j) = ∏ j, (A W j + φ W j (c j)) := by
    intro W c
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [row_update]
    simp only [A, φ]
    ring
  have hbupd : ∀ W c j, b (row (Function.update W k c) j) = φ W j (c j) := by
    intro W c j
    simp only [hbdef, φ, row_update, avgAt_update]
  have hremT : ∀ W c, |rem (A W) (φ W) c| ≤ T (Function.update W k c) := by
    intro W c
    simp only [hTdef, hbupd]
    have hA1 : ∀ j, |A W j| ≤ 1 := by
      intro j; rw [abs_le]; have := avg01 (row W j); constructor <;> linarith
    have hg3 : |A W 3 + φ W 3 (c 3)| ≤ 1 := by
      have : A W 3 + φ W 3 (c 3) = g (Function.update (row W 3) k (c 3)) := by
        simp only [A, φ]; ring
      rw [this, abs_le]; have := hg (Function.update (row W 3) k (c 3)); constructor <;> linarith
    unfold rem
    have t1 : |φ W 0 (c 0) * φ W 1 (c 1) * φ W 2 (c 2) * (A W 3 + φ W 3 (c 3))| ≤
        |φ W 0 (c 0) * φ W 1 (c 1) * φ W 2 (c 2)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hg3
    have t2 : |φ W 0 (c 0) * φ W 1 (c 1) * φ W 3 (c 3) * A W 2| ≤
        |φ W 0 (c 0) * φ W 1 (c 1) * φ W 3 (c 3)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hA1 2)
    have t3 : |φ W 0 (c 0) * φ W 2 (c 2) * φ W 3 (c 3) * A W 1| ≤
        |φ W 0 (c 0) * φ W 2 (c 2) * φ W 3 (c 3)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hA1 1)
    have t4 : |φ W 1 (c 1) * φ W 2 (c 2) * φ W 3 (c 3) * A W 0| ≤
        |φ W 1 (c 1) * φ W 2 (c 2) * φ W 3 (c 3)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hA1 0)
    calc _ ≤ _ := abs4 _ _ _ _
      _ ≤ _ := by linarith
  -- the column-average identity for both laws
  have key : ∀ (ν' : Col → ℝ), GoodLaw ν' → ∀ W,
      ∑ c, ν' c * ∏ j, g (row (Function.update W k c) j) =
        A W 0 * A W 1 * A W 2 * A W 3 + ∑ c, ν' c * rem (A W) (φ W) c := by
    intro ν' hν' W
    simp_rw [hΦ W]
    exact colAvg ν' hν' (A W) (φ W) (hφ W)
  set r : (Fin R → Col) → ℝ := fun W => ∏ i ∈ Finset.univ.erase k, P i (W i) with hrdef
  have hr0 : ∀ W, 0 ≤ r W := fun W => Finset.prod_nonneg fun i _ => (hP i).nonneg _
  have hdiff : E (Function.update P k ν) (fun W => ∏ j, g (row W j)) -
      E (Function.update P k μ) (fun W => ∏ j, g (row W j)) =
      (1 / 81) * ∑ W, r W * (∑ c, ν c * rem (A W) (φ W) c - ∑ c, μ c * rem (A W) (φ W) c) := by
    rw [E_upd, E_upd, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [key ν hν W, key μ hμ W]
    ring
  have hTsum : E (Function.update P k ν) T + E (Function.update P k μ) T =
      (1 / 81) * ∑ W, r W * (∑ c, ν c * T (Function.update W k c) +
        ∑ c, μ c * T (Function.update W k c)) := by
    rw [E_upd, E_upd, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun W _ => ?_
    ring
  have hbound : |E (Function.update P k ν) (fun W => ∏ j, g (row W j)) -
      E (Function.update P k μ) (fun W => ∏ j, g (row W j))| ≤
      E (Function.update P k ν) T + E (Function.update P k μ) T := by
    rw [hdiff, hTsum, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 81)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun W _ => ?_)
    rw [abs_mul, abs_of_nonneg (hr0 W)]
    refine mul_le_mul_of_nonneg_left ?_ (hr0 W)
    refine le_trans (abs_sub _ _) (add_le_add ?_ ?_)
    · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => ?_)
      rw [abs_mul, abs_of_nonneg (hν.nonneg c)]
      exact mul_le_mul_of_nonneg_left (hremT W c) (hν.nonneg c)
    · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => ?_)
      rw [abs_mul, abs_of_nonneg (hμ.nonneg c)]
      exact mul_le_mul_of_nonneg_left (hremT W c) (hμ.nonneg c)
  -- bound E_Q T
  have hET : ∀ (ν' : Col → ℝ), GoodLaw ν' →
      E (Function.update P k ν') T ≤ 4 * (ℓ * a * √a + h * a) := by
    intro ν' hν'
    have hQ : ∀ i, GoodLaw ((Function.update P k ν') i) := by
      intro i
      by_cases hik : i = k
      · subst hik; simp only [Function.update_self]; exact hν'
      · rw [Function.update_of_ne hik]; exact hP i
    have hρ0 : ∀ W : Fin R → Col, 0 ≤ ∏ i, (Function.update P k ν') i (W i) :=
      fun W => Finset.prod_nonneg fun i _ => (hQ i).nonneg _
    have hrow := rowExp (Function.update P k ν') hQ
    have tr := triple (fun W => ∏ i, (Function.update P k ν') i (W i)) hρ0 hrow b L H hsplit hb1
      ℓ h a hℓ hh ha hL hH hA
    unfold E
    simp only [hTdef, mul_add, Finset.sum_add_distrib]
    have := tr 0 1 2
    have := tr 0 1 3
    have := tr 0 2 3
    have := tr 1 2 3
    linarith
  have := hET ν hν
  have := hET μ hμ
  linarith

/-! ### The hybrid argument -/

theorem hybrid_main {R : ℕ} (ν : (Fin 4 → Fin 3) → ℝ) (hν : GoodLaw ν)
    (g : Cube 2 R → ℝ) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1)
    (Lf Hf : Fin R → Cube 2 R → ℝ) (hsplit : ∀ k y, g y - avgAt k g y = Lf k y + Hf k y)
    (ℓ h a : Fin R → ℝ) (hℓ : ∀ k, 0 ≤ ℓ k) (hh : ∀ k, 0 ≤ h k) (ha : ∀ k, 0 ≤ a k)
    (hL : ∀ k, cubeExp (q := 2) (fun y => Lf k y ^ 4) ≤ ℓ k ^ 4)
    (hH : ∀ k, cubeExp (q := 2) (fun y => Hf k y ^ 2) ≤ h k ^ 2)
    (hA : ∀ k, cubeExp (q := 2) (fun y => (g y - avgAt k g y) ^ 2) ≤ a k ^ 2) :
    |∑ W : Fin R → Fin 4 → Fin 3, (∏ i : Fin R, ν (W i)) * ∏ j : Fin 4, g (fun i => W i j) -
        cubeExp (q := 2) g ^ 4| ≤
      10 * ∑ k : Fin R, (ℓ k * a k * Real.sqrt (a k) + h k * a k) := by
  let μ : Col → ℝ := fun _ => 1 / 81
  let Hk : ℕ → Fin R → Col → ℝ := fun m i => if (i : ℕ) < m then μ else ν
  let f : ℕ → ℝ := fun m => E (Hk m) (fun W => ∏ j, g (row W j))
  have hHk : ∀ m i, GoodLaw (Hk m i) := by
    intro m i; simp only [Hk]; split_ifs
    · exact goodLaw_mu
    · exact hν
  have f0 : f 0 = ∑ W : Fin R → Fin 4 → Fin 3, (∏ i : Fin R, ν (W i)) *
      ∏ j : Fin 4, g (fun i => W i j) := by
    simp [f, E, Hk]
    rfl
  have fR : f R = cubeExp (q := 2) g ^ 4 := by
    have : Hk R = fun _ => μ := by
      funext i; simp [Hk, i.isLt]
    simp only [f, this, E]
    exact allMu g
  have hstep : ∀ k : Fin R, |f k - f (k + 1)| ≤ 8 * (ℓ k * a k * √(a k) + h k * a k) := by
    intro k
    have e1 : Hk k = Function.update (Hk k) k ν := by
      funext i
      by_cases hik : i = k
      · subst hik; simp [Hk]
      · rw [Function.update_of_ne hik]
    have e2 : Hk (k + 1) = Function.update (Hk k) k μ := by
      funext i
      by_cases hik : i = k
      · subst hik; simp [Hk]
      · rw [Function.update_of_ne hik]
        have : (i : ℕ) ≠ k := fun e => hik (Fin.ext e)
        simp only [Hk]
        split_ifs <;> first | rfl | omega
    have := step (Hk k) (hHk k) ν μ hν goodLaw_mu g hg k (Lf k) (Hf k) (hsplit k) (ℓ k) (h k) (a k)
      (hℓ k) (hh k) (ha k) (hL k) (hH k) (hA k)
    rw [← e1, ← e2] at this
    exact this
  rw [← f0, ← fR]
  have tele : f 0 - f R = ∑ k : Fin R, (f k - f (k + 1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => f k - f (k + 1)) R, Finset.sum_range_sub']
  rw [tele]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => le_trans (hstep k) ?_
  have : 0 ≤ ℓ k * a k * √(a k) + h k * a k := by
    have := hℓ k; have := hh k; have := ha k; positivity
  linarith

end NSWUGHard.MS.Hybrid_pf

open NSWUGHard NSWUGHard.MS in
theorem solution {R : ℕ} (ν : (Fin 4 → Fin 3) → ℝ) (hν0 : ∀ w, 0 ≤ ν w) (hν1 : ∑ w, ν w = 1)
    (hνp : ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ → ∀ s t : Fin 3,
      ∑ w ∈ Finset.univ.filter (fun w : Fin 4 → Fin 3 => w j₁ = s ∧ w j₂ = t), ν w = 1 / 9)
    (g : Cube 2 R → ℝ) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1)
    (Lf Hf : Fin R → Cube 2 R → ℝ) (hsplit : ∀ k y, g y - avgAt k g y = Lf k y + Hf k y)
    (ℓ h a : Fin R → ℝ) (hℓ : ∀ k, 0 ≤ ℓ k) (hh : ∀ k, 0 ≤ h k) (ha : ∀ k, 0 ≤ a k)
    (hL : ∀ k, cubeExp (q := 2) (fun y => Lf k y ^ 4) ≤ ℓ k ^ 4)
    (hH : ∀ k, cubeExp (q := 2) (fun y => Hf k y ^ 2) ≤ h k ^ 2)
    (hA : ∀ k, cubeExp (q := 2) (fun y => (g y - avgAt k g y) ^ 2) ≤ a k ^ 2) :
    |∑ W : Fin R → Fin 4 → Fin 3, (∏ i : Fin R, ν (W i)) * ∏ j : Fin 4, g (fun i => W i j) -
        cubeExp (q := 2) g ^ 4| ≤
      10 * ∑ k : Fin R, (ℓ k * a k * Real.sqrt (a k) + h k * a k) :=
  NSWUGHard.MS.Hybrid_pf.hybrid_main ν (NSWUGHard.MS.Hybrid_pf.goodLaw_nu ν hν0 hν1 hνp) g hg
    Lf Hf hsplit ℓ h a hℓ hh ha hL hH hA
