-- Prove2me | solution 1 for DiscIsoCurvature.Cube.corollary_5_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:19:59.093277+00:00
-- url     : https://prove2.me/submissions/71af84af-38cc-4c1c-93a6-decf61e2692a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_c8.hex_62.Def_DiscIsoCurvature_Cube_Basic
import Definitions.hex_aa.hex_87.Def_DiscIsoCurvature_Cube_Semigroup
import Definitions.hex_57.hex_e2.Def_DiscIsoCurvature_Cube_Curvature
import Definitions.hex_25.hex_3f.Def_DiscIsoCurvature_Cube_Influence
import Theorems.hex_02.hex_ef.Thm_DiscIsoCurvature_Cube_theorem_5_4

section
namespace DiscIsoCurvature.Cube.Dev.Common

end DiscIsoCurvature.Cube.Dev.Common
end

section
namespace DiscIsoCurvature.Cube.Dev.E39
open Common

noncomputable def ind {n : ℕ} (f : BoolCube n → ℝ) (i : Fin n) (x : BoolCube n) : ℝ :=
  if f (flip x i) ≠ f x then 1 else 0

theorem ind_nonneg {n : ℕ} (f : BoolCube n → ℝ) (i : Fin n) (x : BoolCube n) : 0 ≤ ind f i x := by
  unfold ind; split_ifs <;> norm_num

theorem sq_diff {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) (i : Fin n)
    (x : BoolCube n) : (f (flip x i) - f x) ^ 2 = 4 * ind f i x := by
  unfold ind
  rcases hf x with h | h <;> rcases hf (flip x i) with h' | h' <;> simp [h, h'] <;> norm_num

theorem abs_diff {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) (i : Fin n)
    (x : BoolCube n) : |f (flip x i) - f x| = 2 * ind f i x := by
  unfold ind
  rcases hf x with h | h <;> rcases hf (flip x i) with h' | h' <;> simp [h, h'] <;> norm_num

end DiscIsoCurvature.Cube.Dev.E39
end

section
namespace DiscIsoCurvature.Cube.Dev.E39

theorem expect_smul {n : ℕ} (μ : BoolCube n → ℝ) (c : ℝ) (h : BoolCube n → ℝ) :
    expect μ (fun x => c * h x) = c * expect μ h := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

end DiscIsoCurvature.Cube.Dev.E39
end

section
namespace DiscIsoCurvature.Cube.Dev.Heat

open NormedSpace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end DiscIsoCurvature.Cube.Dev.Heat
end

section
namespace DiscIsoCurvature.Cube.Dev.Markov

/-- Jensen for a probability weight. -/
theorem jensen {Y : Type*} [Fintype Y] (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (h1 : ∑ y, p y = 1)
    (s : Y → ℝ) : (∑ y, p y * s y) ^ 2 ≤ ∑ y, p y * s y ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => Real.sqrt (p y))
    (fun y => Real.sqrt (p y) * s y)
  have e1 : ∀ y, Real.sqrt (p y) * (Real.sqrt (p y) * s y) = p y * s y := fun y => by
    rw [← mul_assoc, Real.mul_self_sqrt (hp y)]
  have e2 : ∀ y, Real.sqrt (p y) ^ 2 = p y := fun y => Real.sq_sqrt (hp y)
  have e3 : ∀ y, (Real.sqrt (p y) * s y) ^ 2 = p y * s y ^ 2 := fun y => by
    rw [mul_pow, e2]
  simp only [e1, e2, e3, h1, one_mul] at this
  exact this

end DiscIsoCurvature.Cube.Dev.Markov
end

section
namespace DiscIsoCurvature.Cube.Dev.C56
open Common E39

theorem expect_mono' {n : ℕ} (μ : BoolCube n → ℝ) (hμ : ∀ x, 0 ≤ μ x) (h1 h2 : BoolCube n → ℝ)
    (h : ∀ x, h1 x ≤ h2 x) : expect μ h1 ≤ expect μ h2 := by
  unfold expect
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hμ x)

theorem expect_nonneg' {n : ℕ} (μ : BoolCube n → ℝ) (hμ : ∀ x, 0 ≤ μ x) (h : BoolCube n → ℝ)
    (h0 : ∀ x, 0 ≤ h x) : 0 ≤ expect μ h := by
  unfold expect
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (h0 x)

theorem gammaI_bool {n : ℕ} (w q : Fin n → BoolCube n → ℝ) (f : BoolCube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (i : Fin n) (x : BoolCube n) :
    gammaI w q i f f x = 2 * (w i x * q i x) * ind f i x := by
  unfold gammaI
  have h : (f (flip x i) - f x) * (f (flip x i) - f x) = 4 * ind f i x := by
    rw [← sq]; exact sq_diff f hf i x
  linear_combination (1 / 2 * w i x * q i x) * h

theorem absDelta_bool {n : ℕ} (w q : Fin n → BoolCube n → ℝ) (f : BoolCube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (i : Fin n) (x : BoolCube n) :
    absDelta w q i f x = 2 * Real.sqrt (1 / 2 * w i x * q i x) * ind f i x := by
  unfold absDelta delta
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_diff f hf]; ring

theorem var_nonneg {n : ℕ} (μ : BoolCube n → ℝ) (hμ : IsDist μ) (f : BoolCube n → ℝ) :
    0 ≤ var μ f := by
  have := Markov.jensen μ hμ.1 hμ.2 f
  unfold var expect
  have e : ∑ x, μ x * f x ^ 2 = ∑ x, μ x * f x ^ 2 := rfl
  simp only [] at this ⊢
  linarith

theorem var_le_one {n : ℕ} (μ : BoolCube n → ℝ) (hμ : IsDist μ) (f : BoolCube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) : var μ f ≤ 1 := by
  unfold var expect
  have h1 : ∀ x, f x ^ 2 = 1 := fun x => by rcases hf x with h | h <;> simp [h]
  simp only [h1, mul_one, hμ.2]
  nlinarith [sq_nonneg (∑ x, μ x * f x)]

theorem expect_smul_aux {n : ℕ} (μ : BoolCube n → ℝ) (c : ℝ) (h : BoolCube n → ℝ) :
    c * expect μ h = expect μ (fun x => c * h x) := (expect_smul μ c h).symm

theorem ind_sq {n : ℕ} (f : BoolCube n → ℝ) (i : Fin n) (x : BoolCube n) :
    ind f i x ^ 2 = ind f i x := by
  unfold ind; split_ifs <;> norm_num

theorem wInfluence_eq_sum {n : ℕ} (μ : BoolCube n → ℝ) (w q : Fin n → BoolCube n → ℝ)
    (f : BoolCube n → ℝ) : wInfluence μ w q f = ∑ i, wInfluenceI μ w q i f := by
  unfold wInfluence wInfluenceI gamma expect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- The facts about a Boolean function under b-bounded rates and weights. -/
theorem boolean_facts {n : ℕ} (b : ℝ) (hb0 : 0 < b) (μ : BoolCube n → ℝ) (hμ : IsDist μ)
    (q w : Fin n → BoolCube n → ℝ) (hqb : IsBBounded b q) (hwb : IsBBounded b w)
    (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    -- Iwi bounds
    (∀ i, 2 * b ^ 2 * influence μ f i ≤ wInfluenceI μ w q i f) ∧
    (∀ i, wInfluenceI μ w q i f ≤ 2 * (1 / b) ^ 2 * influence μ f i) ∧
    (wSqInfluence μ w q f ≤ 2 * (1 / b) ^ 2 * ∑ i, influence μ f i ^ 2) ∧
    (2 * b ^ 2 * ∑ i, influence μ f i ^ 2 ≤ wSqInfluence μ w q f) ∧
    (wSqInfluence μ w q f ≤ wInfluence μ w q f) ∧
    (b * wInfluence μ (unitWeight n) q f ≤ wInfluence μ w q f) := by
  have hμ0 := hμ.1
  have hwlo : ∀ i x, b ≤ w i x := fun i x => (hwb i x).1
  have hwhi : ∀ i x, w i x ≤ 1 / b := fun i x => (hwb i x).2
  have hqlo : ∀ i x, b ≤ q i x := fun i x => (hqb i x).1
  have hqhi : ∀ i x, q i x ≤ 1 / b := fun i x => (hqb i x).2
  have hwpos : ∀ i x, 0 < w i x := fun i x => lt_of_lt_of_le hb0 (hwlo i x)
  have hqpos : ∀ i x, 0 < q i x := fun i x => lt_of_lt_of_le hb0 (hqlo i x)
  have hP : ∀ i, influence μ f i = expect μ (fun x => ind f i x) := fun i => rfl
  have hI : ∀ i, wInfluenceI μ w q i f = expect μ (fun x => 2 * (w i x * q i x) * ind f i x) := by
    intro i; unfold wInfluenceI
    congr 1; funext x; exact gammaI_bool w q f hf i x
  have hI1 : ∀ i, 2 * b ^ 2 * influence μ f i ≤ wInfluenceI μ w q i f := by
    intro i
    rw [hI, hP, expect_smul_aux]
    refine expect_mono' μ hμ0 _ _ fun x => ?_
    have : b ^ 2 ≤ w i x * q i x := by
      rw [sq]; exact mul_le_mul (hwlo i x) (hqlo i x) hb0.le (hwpos i x).le
    exact mul_le_mul_of_nonneg_right (by linarith) (ind_nonneg f i x)
  have hI2 : ∀ i, wInfluenceI μ w q i f ≤ 2 * (1 / b) ^ 2 * influence μ f i := by
    intro i
    rw [hI, hP, expect_smul_aux]
    refine expect_mono' μ hμ0 _ _ fun x => ?_
    have : w i x * q i x ≤ (1 / b) ^ 2 := by
      rw [sq]; exact mul_le_mul (hwhi i x) (hqhi i x) (hqpos i x).le (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) (ind_nonneg f i x)
  have hP0 : ∀ i, 0 ≤ influence μ f i := fun i => expect_nonneg' μ hμ0 _ (ind_nonneg f i)
  set σ := Real.sqrt (1 / 2 * (1 / b) * (1 / b)) with hσ
  set σ' := Real.sqrt (1 / 2 * b * b) with hσ'
  have hσ2 : σ ^ 2 = 1 / 2 * (1 / b) * (1 / b) := Real.sq_sqrt (by positivity)
  have hσ'2 : σ' ^ 2 = 1 / 2 * b * b := Real.sq_sqrt (by positivity)
  have hA_hi : ∀ i, expect μ (absDelta w q i f) ≤ 2 * σ * influence μ f i := by
    intro i
    rw [hP, expect_smul_aux]
    refine expect_mono' μ hμ0 _ _ fun x => ?_
    rw [absDelta_bool w q f hf]
    have : Real.sqrt (1 / 2 * w i x * q i x) ≤ σ := by
      apply Real.sqrt_le_sqrt
      have : w i x * q i x ≤ (1 / b) * (1 / b) :=
        mul_le_mul (hwhi i x) (hqhi i x) (hqpos i x).le (by positivity)
      nlinarith
    exact mul_le_mul_of_nonneg_right (by linarith) (ind_nonneg f i x)
  have hA_lo : ∀ i, 2 * σ' * influence μ f i ≤ expect μ (absDelta w q i f) := by
    intro i
    rw [hP, expect_smul_aux]
    refine expect_mono' μ hμ0 _ _ fun x => ?_
    rw [absDelta_bool w q f hf]
    have : σ' ≤ Real.sqrt (1 / 2 * w i x * q i x) := by
      apply Real.sqrt_le_sqrt
      have : b * b ≤ w i x * q i x := mul_le_mul (hwlo i x) (hqlo i x) hb0.le (hwpos i x).le
      nlinarith
    exact mul_le_mul_of_nonneg_right (by linarith) (ind_nonneg f i x)
  have hA0 : ∀ i, 0 ≤ expect μ (absDelta w q i f) := fun i =>
    expect_nonneg' μ hμ0 _ (fun x => abs_nonneg _)
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ'0 : 0 ≤ σ' := Real.sqrt_nonneg _
  refine ⟨hI1, hI2, ?_, ?_, ?_, ?_⟩
  · unfold wSqInfluence
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc expect μ (absDelta w q i f) ^ 2 ≤ (2 * σ * influence μ f i) ^ 2 :=
          pow_le_pow_left₀ (hA0 i) (hA_hi i) 2
      _ = 2 * (1 / b) ^ 2 * influence μ f i ^ 2 := by
          have : (2 * σ * influence μ f i) ^ 2 = 4 * σ ^ 2 * influence μ f i ^ 2 := by ring
          rw [this, hσ2]; ring
  · unfold wSqInfluence
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc 2 * b ^ 2 * influence μ f i ^ 2 = (2 * σ' * influence μ f i) ^ 2 := by
          have : (2 * σ' * influence μ f i) ^ 2 = 4 * σ' ^ 2 * influence μ f i ^ 2 := by ring
          rw [this, hσ'2]; ring
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (mul_nonneg two_pos.le hσ'0) (hP0 i)) (hA_lo i) 2
  · rw [wInfluence_eq_sum]
    unfold wSqInfluence
    refine Finset.sum_le_sum fun i _ => ?_
    have hj := Markov.jensen μ hμ.1 hμ.2 (absDelta w q i f)
    have hsq : ∀ x, absDelta w q i f x ^ 2 = 2 * (w i x * q i x) * ind f i x := by
      intro x
      rw [absDelta_bool w q f hf]
      have hc : 0 ≤ 1 / 2 * w i x * q i x := by have := hwpos i x; have := hqpos i x; positivity
      have h1 := Real.sq_sqrt hc
      have h2 := ind_sq f i x
      calc (2 * Real.sqrt (1 / 2 * w i x * q i x) * ind f i x) ^ 2
          = 4 * (Real.sqrt (1 / 2 * w i x * q i x)) ^ 2 * ind f i x ^ 2 := by ring
        _ = _ := by rw [h1, h2]; ring
    have e : ∑ x, μ x * absDelta w q i f x ^ 2 = wInfluenceI μ w q i f := by
      rw [hI]; unfold expect
      exact Finset.sum_congr rfl fun x _ => by rw [hsq x]
    rw [← e]
    exact hj
  · unfold wInfluence
    rw [expect_smul_aux]
    refine expect_mono' μ hμ0 _ _ fun x => ?_
    unfold gamma
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold gammaI unitWeight
    nlinarith [mul_nonneg (sub_nonneg.2 (hwlo i x)) (mul_nonneg (hqpos i x).le
      (mul_self_nonneg (f (flip x i) - f x)))]

end DiscIsoCurvature.Cube.Dev.C56
end

section
namespace DiscIsoCurvature.Cube.Dev.C56
open Common E39

theorem aux_LK (L K Λ : ℝ) (hK0 : 0 ≤ K) (hΛ : 0 ≤ Λ) (h : L - K ≤ Λ) :
    L / (1 + K) ≤ 1 + Λ := by
  rw [div_le_iff₀ (by positivity : 0 < 1 + K)]
  by_cases hLK : L ≤ K
  · nlinarith [mul_nonneg hΛ (by positivity : (0:ℝ) ≤ 1 + K)]
  · push Not at hLK
    nlinarith [mul_nonneg hK0 (sub_nonneg.2 hLK.le),
      mul_le_mul_of_nonneg_right (by linarith : 1 + L - K ≤ 1 + Λ)
        (by positivity : (0:ℝ) ≤ 1 + K)]

theorem e_aux (c b X V L K : ℝ) :
    c * b ^ 3 / (1 + K) * X * L * V = c * b ^ 3 * X * V * (L / (1 + K)) := by ring

theorem main_bound (c₂ : ℝ) (hc₂ : 0 < c₂) (b : ℝ) (hb0 : 0 < b) {n : ℕ} (μ : BoolCube n → ℝ)
    (q w : Fin n → BoolCube n → ℝ) (ρc ρl : ℝ) (hμ : IsDist μ)
    (hqb : IsBBounded b q) (hwb : IsBBounded b w) (hρl : 0 < ρl) (f : BoolCube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1)
    (h39 : c₂ * (b ^ 2 * ρl ^ 2 / (ρl + max (-ρc) 0)) * var μ f *
        (1 + Real.log (wInfluence μ w q f / wSqInfluence μ w q f))
      ≤ wInfluence μ (unitWeight n) q f) :
    c₂ * b ^ 3 * (ρl ^ 2 / (ρl + max (-ρc) 0)) * var μ f ≤ wInfluence μ w q f ∧
    (0 < ⨆ i, wInfluenceI μ w q i f →
      c₂ * b ^ 3 / (1 + max (Real.log (1 / (2 * b ^ 6))) 0) * (ρl ^ 2 / (ρl + max (-ρc) 0))
        * Real.log (1 / ⨆ i, wInfluenceI μ w q i f) * var μ f ≤ wInfluence μ w q f) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := boolean_facts b hb0 μ hμ q w hqb hwb f hf
  have hμ0 := hμ.1
  set X := ρl ^ 2 / (ρl + max (-ρc) 0) with hXdef
  set Iw := wInfluence μ w q f with hIw
  set J := wSqInfluence μ w q f with hJ
  set M := ⨆ i, wInfluenceI μ w q i f with hM
  set K := max (Real.log (1 / (2 * b ^ 6))) 0 with hK
  have hκ : 0 ≤ max (-ρc) 0 := le_max_right _ _
  have hX0 : 0 < X := div_pos (pow_pos hρl 2) (by linarith)
  have hK0 : 0 ≤ K := le_max_right _ _
  have hP0 : ∀ i, 0 ≤ influence μ f i := fun i => expect_nonneg' μ hμ0 _ (ind_nonneg f i)
  have hIwi0 : ∀ i, 0 ≤ wInfluenceI μ w q i f := fun i => by
    exact le_trans (by have := hP0 i; positivity) (h1 i)
  have hIw0 : 0 ≤ Iw := by rw [hIw, wInfluence_eq_sum]; exact Finset.sum_nonneg fun i _ => hIwi0 i
  have hMge : ∀ i, wInfluenceI μ w q i f ≤ M := fun i =>
    le_ciSup (f := fun i => wInfluenceI μ w q i f) (Set.finite_range _).bddAbove i
  have hM0 : 0 ≤ M := Real.iSup_nonneg hIwi0
  have hVar0 := var_nonneg μ hμ f
  have hS0 : 0 ≤ ∑ i, influence μ f i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hJ0 : 0 ≤ J := by
    have : 0 ≤ 2 * b ^ 2 * ∑ i, influence μ f i ^ 2 := by positivity
    linarith
  have hΛ : 0 ≤ Real.log (Iw / J) := by
    by_cases hJz : J = 0
    · rw [hJz, div_zero, Real.log_zero]
    · have hJp : 0 < J := lt_of_le_of_ne hJ0 (Ne.symm hJz)
      exact Real.log_nonneg ((one_le_div hJp).2 h5)
  have hU0 : 0 ≤ c₂ * b ^ 3 * X * var μ f := by positivity
  have hchain : c₂ * b ^ 3 * X * var μ f * (1 + Real.log (Iw / J)) ≤ Iw := by
    have hq1 : b ^ 2 * ρl ^ 2 / (ρl + max (-ρc) 0) = b ^ 2 * X := by rw [hXdef]; ring
    rw [hq1] at h39
    have e : b * (c₂ * (b ^ 2 * X) * var μ f * (1 + Real.log (Iw / J)))
        = c₂ * b ^ 3 * X * var μ f * (1 + Real.log (Iw / J)) := by ring
    have h7 : b * (c₂ * (b ^ 2 * X) * var μ f * (1 + Real.log (Iw / J)))
        ≤ b * wInfluence μ (unitWeight n) q f := mul_le_mul_of_nonneg_left h39 hb0.le
    linarith
  refine ⟨?_, ?_⟩
  · nlinarith [mul_nonneg hU0 hΛ]
  · intro hMpos
    set L := Real.log (1 / M) with hL
    by_cases hLle : L ≤ 0
    · have hc : 0 ≤ c₂ * b ^ 3 / (1 + K) * X := by positivity
      have := mul_nonpos_of_nonneg_of_nonpos hc hLle
      have := mul_nonpos_of_nonpos_of_nonneg this hVar0
      linarith
    · push Not at hLle
      -- J > 0
      have hJp : 0 < J := by
        by_contra hJn
        have hJz : J ≤ 0 := not_lt.1 hJn
        have hSz : ∑ i, influence μ f i ^ 2 = 0 := by
          have : 2 * b ^ 2 * ∑ i, influence μ f i ^ 2 ≤ 0 := by linarith
          have hb2 : 0 < 2 * b ^ 2 := by positivity
          nlinarith
        have hPz : ∀ i, influence μ f i = 0 := fun i => by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (influence μ f i))).1 hSz i
            (Finset.mem_univ i)
          exact pow_eq_zero_iff (two_ne_zero) |>.1 this
        have : M ≤ 0 := Real.iSup_le (fun i => by have := h2 i; rw [hPz i, mul_zero] at this; exact this) le_rfl
        linarith
      have hS : b ^ 2 / 2 * J ≤ ∑ i, influence μ f i ^ 2 := by
        have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ b ^ 2 / 2)
        have e : b ^ 2 / 2 * (2 * (1 / b) ^ 2 * ∑ i, influence μ f i ^ 2) = ∑ i, influence μ f i ^ 2 := by
          field_simp
        linarith
      have hIM : 4 * b ^ 4 * ∑ i, influence μ f i ^ 2 ≤ Iw * M := by
        rw [hIw, wInfluence_eq_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have h8 : (2 * b ^ 2 * influence μ f i) * (2 * b ^ 2 * influence μ f i) ≤
            wInfluenceI μ w q i f * wInfluenceI μ w q i f :=
          mul_self_le_mul_self (by have := hP0 i; positivity) (h1 i)
        have h9 := mul_le_mul_of_nonneg_left (hMge i) (hIwi0 i)
        nlinarith
      have hmain : 2 * b ^ 6 * J ≤ Iw * M := by
        have := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 4 * b ^ 4)
        have e : 2 * b ^ 6 * J = 4 * b ^ 4 * (b ^ 2 / 2 * J) := by ring
        linarith
      have hratio : 2 * b ^ 6 / M ≤ Iw / J := by
        rw [div_le_div_iff₀ hMpos hJp]; exact hmain
      have hlog : Real.log (2 * b ^ 6 / M) ≤ Real.log (Iw / J) :=
        Real.log_le_log (by positivity) hratio
      have hlogdiv : Real.log (2 * b ^ 6 / M) = Real.log (2 * b ^ 6) + L := by
        rw [Real.log_div (by positivity) hMpos.ne', hL, one_div, Real.log_inv]; ring
      have hKge : -Real.log (2 * b ^ 6) ≤ K := by
        have : Real.log (1 / (2 * b ^ 6)) = -Real.log (2 * b ^ 6) := by
          rw [one_div, Real.log_inv]
        rw [← this]; exact le_max_left _ _
      have hΛK : L / (1 + K) ≤ 1 + Real.log (Iw / J) :=
        aux_LK L K _ hK0 hΛ (by linarith)
      rw [e_aux]
      calc _ ≤ c₂ * b ^ 3 * X * var μ f * (1 + Real.log (Iw / J)) :=
            mul_le_mul_of_nonneg_left hΛK hU0
        _ ≤ Iw := hchain

end DiscIsoCurvature.Cube.Dev.C56
end

section
namespace DiscIsoCurvature.Cube.Dev.C56aux

theorem log_le_half (y : ℝ) (hy : 0 < y) : Real.log y ≤ y / 2 := by
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < y / 2)
  rw [Real.log_div hy.ne' (by norm_num)] at h
  have := Real.log_two_lt_d9
  linarith

theorem a_log_le_sqrt (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    a * Real.log (1 / a) ≤ Real.sqrt a := by
  set s := Real.sqrt a with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 ha
  have hsa : s ^ 2 = a := Real.sq_sqrt ha.le
  have h1 : Real.log (1 / a) ≤ (1 / s) := by
    have : Real.log (1 / a) = 2 * Real.log (1 / s) := by
      rw [← hsa, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow]; push_cast; ring
    rw [this]
    have := log_le_half (1 / s) (by positivity)
    linarith
  calc a * Real.log (1 / a) ≤ a * (1 / s) := mul_le_mul_of_nonneg_left h1 ha.le
    _ = s := by rw [← hsa]; field_simp

theorem part42 (n : ℕ) (hn : 0 < (n : ℝ)) (a X M Iw V c1 C0 : ℝ) (hc1 : 0 < c1) (hC0 : 0 < C0)
    (ha : 0 < a) (hX : X = a * n) (hM0 : 0 ≤ M) (hIwM : Iw ≤ n * M) (hV0 : 0 ≤ V) (hV1 : V ≤ 1)
    (key0 : C0 * X * V ≤ Iw) (key2 : 0 < M → c1 * X * Real.log (1 / M) * V ≤ Iw) :
    min (c1 / 2) 1 * a * Real.log (1 / a) * V ≤ M := by
  have hc : 0 < min (c1 / 2) 1 := lt_min (by positivity) one_pos
  by_cases ha1 : 1 ≤ a
  · have hlg : Real.log (1 / a) ≤ 0 :=
      Real.log_nonpos (by positivity) (by rw [div_le_one ha]; exact ha1)
    have h1 : 0 ≤ min (c1 / 2) 1 * a := by positivity
    have := mul_nonpos_of_nonneg_of_nonpos h1 hlg
    have := mul_nonpos_of_nonpos_of_nonneg this hV0
    linarith
  · push Not at ha1
    have hlg0 : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
    by_cases hM : Real.sqrt a ≤ M
    · have h1 := a_log_le_sqrt a ha ha1
      have hmin1 : min (c1 / 2) 1 ≤ 1 := min_le_right _ _
      have h2 : min (c1 / 2) 1 * (a * Real.log (1 / a)) ≤ a * Real.log (1 / a) :=
        mul_le_of_le_one_left (by positivity) hmin1
      have h3 : min (c1 / 2) 1 * (a * Real.log (1 / a)) * V ≤ a * Real.log (1 / a) :=
        calc _ ≤ min (c1 / 2) 1 * (a * Real.log (1 / a)) * 1 :=
              mul_le_mul_of_nonneg_left hV1 (by positivity)
          _ ≤ _ := by linarith
      calc min (c1 / 2) 1 * a * Real.log (1 / a) * V
          = min (c1 / 2) 1 * (a * Real.log (1 / a)) * V := by ring
        _ ≤ M := by linarith
    · push Not at hM
      by_cases hM00 : M = 0
      · have hIw0 : Iw ≤ 0 := by rw [hM00] at hIwM; simpa using hIwM
        have hX0 : 0 < X := by rw [hX]; positivity
        have : C0 * X * V ≤ 0 := le_trans key0 hIw0
        have hV : V = 0 := by
          by_contra hne
          have : 0 < V := lt_of_le_of_ne hV0 (Ne.symm hne)
          have := mul_pos (mul_pos hC0 hX0) this
          linarith
        rw [hV, hM00]; simp
      · have hMp : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hM00)
        have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
        have hL : 1 / 2 * Real.log (1 / a) ≤ Real.log (1 / M) := by
          have h1 : Real.log (1 / Real.sqrt a) ≤ Real.log (1 / M) :=
            Real.log_le_log (by positivity) (one_div_le_one_div_of_le hMp hM.le)
          have h2 : Real.log (1 / Real.sqrt a) = 1 / 2 * Real.log (1 / a) := by
            simp only [one_div, Real.log_inv, Real.log_sqrt ha.le]; ring
          linarith
        have hk := key2 hMp
        have hnM : c1 * (a * n) * Real.log (1 / M) * V ≤ n * M := by
          rw [← hX]; linarith
        have hlgM : 0 ≤ Real.log (1 / M) := le_trans (by positivity) hL
        have h4 : c1 * a * Real.log (1 / M) * V ≤ M := by
          have : (n : ℝ) * (c1 * a * Real.log (1 / M) * V) ≤ n * M := by nlinarith
          exact le_of_mul_le_mul_left this hn
        have hmin : min (c1 / 2) 1 ≤ c1 / 2 := min_le_left _ _
        calc min (c1 / 2) 1 * a * Real.log (1 / a) * V
            ≤ (c1 / 2) * a * Real.log (1 / a) * V := by
              apply mul_le_mul_of_nonneg_right _ hV0
              apply mul_le_mul_of_nonneg_right _ hlg0
              exact mul_le_mul_of_nonneg_right hmin ha.le
          _ ≤ c1 * a * Real.log (1 / M) * V := by
              apply mul_le_mul_of_nonneg_right _ hV0
              have : c1 * a ≥ 0 := by positivity
              nlinarith
          _ ≤ M := h4

end DiscIsoCurvature.Cube.Dev.C56aux
end

section
namespace DiscIsoCurvature.Cube

theorem chk_corollary_5_6 :
    (∀ b : ℝ, 0 < b → b ≤ 1 → ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (μ : BoolCube n → ℝ) (q w : Fin n → BoolCube n → ℝ) (ρcsge ρlsi : ℝ),
        IsDist μ → IsReversible μ q → IsBBounded b q → IsBBounded b w →
        CSGEAt μ q w ρcsge 0 → LSI μ q ρlsi →
        ∀ f : BoolCube n → ℝ, IsBoolean f →
          c * (ρlsi ^ 2 / (ρlsi + max (-ρcsge) 0))
              * Real.log (1 / ⨆ i, wInfluenceI μ w q i f) * var μ f
            ≤ wInfluence μ w q f) ∧
    (∀ b : ℝ, 0 < b → b ≤ 1 → ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (μ : BoolCube n → ℝ) (q w : Fin n → BoolCube n → ℝ) (ρcsge ρlsi : ℝ),
        IsDist μ → IsReversible μ q → IsBBounded b q → IsBBounded b w →
        CSGEAt μ q w ρcsge 0 → LSI μ q ρlsi →
        ∀ f : BoolCube n → ℝ, IsBoolean f →
          c * (ρlsi ^ 2 / ((ρlsi + max (-ρcsge) 0) * n))
              * Real.log ((ρlsi + max (-ρcsge) 0) * n / ρlsi ^ 2) * var μ f
            ≤ ⨆ i, wInfluenceI μ w q i f) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, H⟩ := theorem_5_4
  -- the shared consequence of Theorem 5.4
  have core : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ (n : ℕ) (μ : BoolCube n → ℝ)
      (q w : Fin n → BoolCube n → ℝ) (ρcsge ρlsi : ℝ),
        IsDist μ → IsReversible μ q → IsBBounded b q → IsBBounded b w →
        CSGEAt μ q w ρcsge 0 → LSI μ q ρlsi →
        ∀ f : BoolCube n → ℝ, IsBoolean f →
          c₂ * b ^ 3 * (ρlsi ^ 2 / (ρlsi + max (-ρcsge) 0)) * var μ f ≤ wInfluence μ w q f ∧
          (0 < ⨆ i, wInfluenceI μ w q i f →
            c₂ * b ^ 3 / (1 + max (Real.log (1 / (2 * b ^ 6))) 0) *
              (ρlsi ^ 2 / (ρlsi + max (-ρcsge) 0))
              * Real.log (1 / ⨆ i, wInfluenceI μ w q i f) * var μ f ≤ wInfluence μ w q f) := by
    intro b hb0 hb1 n μ q w ρcsge ρlsi hμ hrev hqb hwb h0 hl f hf
    have hqpos : IsPositive q := fun i x => lt_of_lt_of_le hb0 (hqb i x).1
    have h5 := (H n μ q w b ρcsge ρlsi hμ hqpos hrev hb0 hb1 hwb h0 hl f).2
    exact Dev.C56.main_bound c₂ hc₂ b hb0 μ q w ρcsge ρlsi hμ hqb hwb hl.1 f hf h5
  have hIwi0 : ∀ (b : ℝ) (hb0 : 0 < b) (n : ℕ) (μ : BoolCube n → ℝ) (q w : Fin n → BoolCube n → ℝ),
      IsDist μ → IsBBounded b q → IsBBounded b w → ∀ f : BoolCube n → ℝ, IsBoolean f →
      ∀ i, 0 ≤ wInfluenceI μ w q i f := by
    intro b hb0 n μ q w hμ hqb hwb f hf i
    obtain ⟨h1, _⟩ := Dev.C56.boolean_facts b hb0 μ hμ q w hqb hwb f hf
    have hP : 0 ≤ influence μ f i := Dev.C56.expect_nonneg' μ hμ.1 _ (Dev.E39.ind_nonneg f i)
    exact le_trans (by positivity) (h1 i)
  refine ⟨?_, ?_⟩
  · intro b hb0 hb1
    refine ⟨c₂ * b ^ 3 / (1 + max (Real.log (1 / (2 * b ^ 6))) 0), by positivity, ?_⟩
    intro n μ q w ρcsge ρlsi hμ hrev hqb hwb h0 hl f hf
    obtain ⟨h1, h2⟩ := core b hb0 hb1 n μ q w ρcsge ρlsi hμ hrev hqb hwb h0 hl f hf
    have hM0 : 0 ≤ ⨆ i, wInfluenceI μ w q i f :=
      Real.iSup_nonneg (hIwi0 b hb0 n μ q w hμ hqb hwb f hf)
    have hX0 : 0 ≤ ρlsi ^ 2 / (ρlsi + max (-ρcsge) 0) :=
      div_nonneg (sq_nonneg _) (by linarith [le_max_right (-ρcsge) 0, hl.1])
    have hIw0 : 0 ≤ wInfluence μ w q f := by
      refine le_trans ?_ h1
      have := Dev.C56.var_nonneg μ hμ f
      positivity
    rcases hM0.eq_or_lt with hz | hp
    · rw [← hz]
      simpa using hIw0
    · exact h2 hp
  · intro b hb0 hb1
    refine ⟨min (c₂ * b ^ 3 / (1 + max (Real.log (1 / (2 * b ^ 6))) 0) / 2) 1,
      lt_min (by positivity) one_pos, ?_⟩
    intro n μ q w ρcsge ρlsi hμ hrev hqb hwb h0 hl f hf
    obtain ⟨h1, h2⟩ := core b hb0 hb1 n μ q w ρcsge ρlsi hμ hrev hqb hwb h0 hl f hf
    have hI0 := hIwi0 b hb0 n μ q w hμ hqb hwb f hf
    have hM0 : 0 ≤ ⨆ i, wInfluenceI μ w q i f := Real.iSup_nonneg hI0
    have hκ : 0 ≤ max (-ρcsge) 0 := le_max_right _ _
    have hρ := hl.1
    have hV0 := Dev.C56.var_nonneg μ hμ f
    have hV1 := Dev.C56.var_le_one μ hμ f hf
    by_cases hn : n = 0
    · subst hn
      simpa using hM0
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hden : 0 < ρlsi + max (-ρcsge) 0 := by linarith
      have hMge : ∀ i, wInfluenceI μ w q i f ≤ ⨆ i, wInfluenceI μ w q i f := fun i =>
        le_ciSup (f := fun i => wInfluenceI μ w q i f) (Set.finite_range _).bddAbove i
      have hIwM : wInfluence μ w q f ≤ n * ⨆ i, wInfluenceI μ w q i f := by
        rw [Dev.C56.wInfluence_eq_sum]
        calc ∑ i, wInfluenceI μ w q i f ≤ ∑ _i : Fin n, ⨆ i, wInfluenceI μ w q i f :=
              Finset.sum_le_sum fun i _ => hMge i
          _ = n * ⨆ i, wInfluenceI μ w q i f := by simp
      have ha : 0 < ρlsi ^ 2 / ((ρlsi + max (-ρcsge) 0) * n) := by positivity
      have hX : ρlsi ^ 2 / (ρlsi + max (-ρcsge) 0) =
          ρlsi ^ 2 / ((ρlsi + max (-ρcsge) 0) * n) * n := by field_simp
      have hlog : (ρlsi + max (-ρcsge) 0) * n / ρlsi ^ 2 =
          1 / (ρlsi ^ 2 / ((ρlsi + max (-ρcsge) 0) * n)) := by rw [one_div_div]
      rw [hlog]
      exact Dev.C56aux.part42 n hnpos _ _ _ _ _ _ (c₂ * b ^ 3)
        (by positivity) (by positivity) ha hX hM0 hIwM hV0 hV1 h1 h2

end DiscIsoCurvature.Cube
end

theorem solution : type_of% @DiscIsoCurvature.Cube.chk_corollary_5_6 := @DiscIsoCurvature.Cube.chk_corollary_5_6
