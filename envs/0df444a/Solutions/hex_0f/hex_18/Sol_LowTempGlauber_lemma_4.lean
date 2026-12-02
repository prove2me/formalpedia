-- Prove2me | solution 1 for LowTempGlauber.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:14:23.81028+00:00
-- url     : https://prove2.me/submissions/af755104-ae9c-45ee-9f35-44965994040d

import Mathlib
import Definitions.hex_75.hex_b7.Def_mm_mixing
import Definitions.hex_8e.hex_a2.Def_SKWeakPoincare_fMean
import Definitions.hex_d3.hex_e7.Def_LowTempGlauber_ChainLayer

section
namespace LowTempGlauber.Dev.L4

open MarkovMixing
open scoped Matrix

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- `(P f)(x) = Σ_y P x y f y`. -/
def pf (P : Matrix Ω Ω ℝ) (f : Ω → ℝ) (x : Ω) : ℝ := ∑ y, P x y * f y

/-- `⟨u, v⟩_π`. -/
def ip (π : Ω → ℝ) (u v : Ω → ℝ) : ℝ := ∑ x, π x * u x * v x

theorem pf_pow_succ (P : Matrix Ω Ω ℝ) (t : ℕ) (f : Ω → ℝ) :
    pf (P ^ (t+1)) f = pf P (pf (P ^ t) f) := by
  funext x
  have : (P ^ (t+1)) *ᵥ f = P *ᵥ ((P ^ t) *ᵥ f) := by
    rw [Matrix.mulVec_mulVec, pow_succ']
  have := congrFun this x
  simpa [pf, Matrix.mulVec, dotProduct] using this

theorem pf_pow_zero (P : Matrix Ω Ω ℝ) (f : Ω → ℝ) : pf (P ^ 0) f = f := by
  funext x; simp [pf, Matrix.one_apply]

/-- stationarity from detailed balance. -/
theorem stat (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) (hP : IsStochastic P) (hrev : DetailedBalance P π)
    (y : Ω) : ∑ x, π x * P x y = π y := by
  have : ∀ x, π x * P x y = π y * P y x := fun x => hrev x y
  simp only [this, ← Finset.mul_sum, hP.2, mul_one]

theorem stat_pf (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) (hP : IsStochastic P) (hrev : DetailedBalance P π)
    (f : Ω → ℝ) : ∑ x, π x * pf P f x = ∑ y, π y * f y := by
  unfold pf
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have : ∀ x, π x * (P x y * f y) = (π x * P x y) * f y := fun x => by ring
  simp only [this, ← Finset.sum_mul, stat P π hP hrev y]

theorem selfadj (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) (hrev : DetailedBalance P π) (u v : Ω → ℝ) :
    ip π u (pf P v) = ip π (pf P u) v := by
  unfold ip pf
  have h1 : ∀ x, π x * u x * ∑ y, P x y * v y = ∑ y, (π x * P x y) * (u x * v y) := fun x => by
    simp only [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring)
  have h2 : ∀ x, π x * (∑ y, P x y * u y) * v x = ∑ y, (π x * P x y) * (u y * v x) := fun x => by
    simp only [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl (fun y _ => by ring)
  simp only [h1, h2]
  rw [Finset.sum_comm (f := fun x y => (π x * P x y) * (u y * v x))]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [hrev y x]

theorem contr (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) (hπ : ∀ x, 0 ≤ π x) (hP : IsStochastic P) (hrev : DetailedBalance P π)
    (u : Ω → ℝ) : ip π (pf P u) (pf P u) ≤ ip π u u := by
  have h : ∀ x, pf P u x * pf P u x ≤ pf P (fun y => u y * u y) x := by
    intro x
    have h0 : 0 ≤ ∑ y, P x y * (u y - pf P u x) ^ 2 :=
      Finset.sum_nonneg (fun y _ => mul_nonneg (hP.1 x y) (sq_nonneg _))
    have key : ∀ m : ℝ, ∑ y, P x y * (u y - m) ^ 2 =
        ∑ y, P x y * (u y * u y) - 2 * m * ∑ y, P x y * u y + m ^ 2 := by
      intro m
      have e : ∀ y, P x y * (u y - m) ^ 2 =
          P x y * (u y * u y) - 2 * m * (P x y * u y) + m ^ 2 * P x y := fun y => by ring
      simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hP.2 x]
      ring
    have := key (pf P u x)
    have hpf : ∑ y, P x y * u y = pf P u x := rfl
    have hpf2 : ∑ y, P x y * (u y * u y) = pf P (fun y => u y * u y) x := rfl
    rw [hpf, hpf2] at this
    linarith
  calc ip π (pf P u) (pf P u) ≤ ∑ x, π x * pf P (fun y => u y * u y) x :=
        Finset.sum_le_sum (fun x _ => by
          have := mul_le_mul_of_nonneg_left (h x) (hπ x)
          simpa [mul_assoc] using this)
    _ = ∑ y, π y * (u y * u y) := stat_pf P π hP hrev _
    _ = ip π u u := Finset.sum_congr rfl (fun y _ => by ring)


theorem ip_nonneg (π : Ω → ℝ) (hπ : ∀ x, 0 ≤ π x) (u : Ω → ℝ) : 0 ≤ ip π u u :=
  Finset.sum_nonneg (fun x _ => by
    have := mul_nonneg (hπ x) (mul_self_nonneg (u x)); simpa [mul_assoc] using this)

theorem ip_sub (π : Ω → ℝ) (u v : Ω → ℝ) :
    ip π (fun x => u x - v x) (fun x => u x - v x) = ip π u u - 2 * ip π u v + ip π v v := by
  unfold ip
  have : ∀ x, π x * (u x - v x) * (u x - v x) = π x * u x * u x - 2 * (π x * u x * v x) + π x * v x * v x :=
    fun x => by ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem ip_le (π : Ω → ℝ) (hπ : ∀ x, 0 ≤ π x) (u v : Ω → ℝ) :
    ip π u v ≤ (ip π u u + ip π v v) / 2 := by
  have := ip_nonneg π hπ (fun x => u x - v x)
  rw [ip_sub] at this
  linarith

theorem ip_comm (π : Ω → ℝ) (u v : Ω → ℝ) : ip π u v = ip π v u := by
  unfold ip; exact Finset.sum_congr rfl (fun x _ => by ring)

theorem pf_add_smul (P : Matrix Ω Ω ℝ) (u v : Ω → ℝ) (t : ℝ) :
    pf P (fun x => u x + t * v x) = fun x => pf P u x + t * pf P v x := by
  funext x; unfold pf
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun y _ => by ring)

theorem ip_add_smul (π : Ω → ℝ) (u v w : Ω → ℝ) (t : ℝ) :
    ip π w (fun x => u x + t * v x) = ip π w u + t * ip π w v := by
  unfold ip
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun y _ => by ring)

theorem ip_add_smul' (π : Ω → ℝ) (u v w : Ω → ℝ) (t : ℝ) :
    ip π (fun x => u x + t * v x) w = ip π u w + t * ip π v w := by
  rw [ip_comm, ip_add_smul, ip_comm π w u, ip_comm π w v]

theorem cs_form (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) (hrev : DetailedBalance P π)
    (hspec : ∀ f : Ω → ℝ, 0 ≤ ip π f (pf P f)) (u v : Ω → ℝ) :
    ip π u (pf P v) ^ 2 ≤ ip π u (pf P u) * ip π v (pf P v) := by
  have hsym : ip π v (pf P u) = ip π u (pf P v) := by
    rw [selfadj P π hrev, ip_comm]
  have key : ∀ t : ℝ, 0 ≤ ip π v (pf P v) * (t * t) + (2 * ip π u (pf P v)) * t + ip π u (pf P u) := by
    intro t
    have h := hspec (fun x => u x + t * v x)
    rw [pf_add_smul, ip_add_smul, ip_add_smul', ip_add_smul', hsym] at h
    nlinarith [h]
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith [this]

theorem sq_pf (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) (hπ : ∀ x, 0 ≤ π x) (hP : IsStochastic P)
    (hrev : DetailedBalance P π) (hspec : ∀ f : Ω → ℝ, 0 ≤ ip π f (pf P f)) (g : Ω → ℝ) :
    ip π (pf P g) (pf P g) ≤ ip π g (pf P g) := by
  set q := ip π (pf P g) (pf P g) with hq
  have h1 : ip π g (pf P (pf P g)) = q := by rw [selfadj P π hrev]
  have h2 : ip π (pf P g) (pf P (pf P g)) ≤ q := by
    have := ip_le π hπ (pf P g) (pf P (pf P g))
    have h3 := contr P π hπ hP hrev (pf P g)
    linarith
  have h4 := cs_form P π hrev hspec g (pf P g)
  rw [h1] at h4
  have h5 := hspec g
  have h6 := ip_nonneg π hπ (pf P g)
  rcases h6.eq_or_lt with h | h
  · rw [← hq] at h; linarith
  · by_contra hcon
    push_neg at hcon
    nlinarith [h4, h2, h5]


theorem var_ip (π : Ω → ℝ) (h1 : ∑ x, π x = 1) (f : Ω → ℝ) :
    LowTempGlauber.variance π f = ip π f f - (∑ x, π x * f x) ^ 2 := by
  unfold LowTempGlauber.variance ip
  have e : ∀ x y, π x * π y * (f x - f y) ^ 2 =
      (π x * f x ^ 2) * π y - 2 * ((π x * f x) * (π y * f y)) + π x * (π y * f y ^ 2) := fun x y => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h1]
  have : ∀ x, π x * f x * f x = π x * f x ^ 2 := fun x => by ring
  simp only [this]
  ring

theorem dir_ip (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) (hP : IsStochastic P) (hrev : DetailedBalance P π)
    (f : Ω → ℝ) : LowTempGlauber.dirichlet P π f = ip π f f - ip π f (pf P f) := by
  unfold LowTempGlauber.dirichlet ip pf
  have e : ∀ x y, π x * P x y * (f x - f y) ^ 2 =
      (π x * f x ^ 2) * P x y - 2 * (π x * f x * (P x y * f y)) + (π x * P x y) * f y ^ 2 := fun x y => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hP.2]
  rw [Finset.sum_comm (f := fun x y => (π x * P x y) * f y ^ 2)]
  have : ∀ y, ∑ x, (π x * P x y) * f y ^ 2 = π y * f y ^ 2 := fun y => by
    rw [← Finset.sum_mul, stat P π hP hrev y]
  simp only [this]
  have h2 : ∀ x, π x * f x * f x = π x * f x ^ 2 := fun x => by ring
  simp only [h2, mul_one]
  ring

theorem var_nonneg (π : Ω → ℝ) (hπ : ∀ x, 0 ≤ π x) (f : Ω → ℝ) : 0 ≤ LowTempGlauber.variance π f := by
  unfold LowTempGlauber.variance
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ =>
    mul_nonneg (mul_nonneg (hπ x) (hπ y)) (sq_nonneg _)))

theorem var_pf (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) (h1 : ∑ x, π x = 1) (hπ : ∀ x, 0 ≤ π x)
    (hP : IsStochastic P) (hrev : DetailedBalance P π)
    (hspec : ∀ f : Ω → ℝ, 0 ≤ ip π f (pf P f)) (f : Ω → ℝ) :
    LowTempGlauber.variance π (pf P f) ≤
      LowTempGlauber.variance π f - LowTempGlauber.dirichlet P π f := by
  rw [var_ip π h1, var_ip π h1, dir_ip P π hP hrev]
  have h := sq_pf P π hπ hP hrev hspec f
  have h2 := stat_pf P π hP hrev f
  have : ∑ x, π x * pf P f x = ∑ x, π x * f x := h2
  rw [this]
  linarith

theorem osc_nonneg [Nonempty Ω] (g : Ω → ℝ) : 0 ≤ LowTempGlauber.osc g := by
  unfold LowTempGlauber.osc
  obtain ⟨x⟩ := ‹Nonempty Ω›
  have hb : BddAbove (Set.range g) := (Set.finite_range g).bddAbove
  have hb' : BddBelow (Set.range g) := (Set.finite_range g).bddBelow
  have := le_ciSup hb x
  have := ciInf_le hb' x
  linarith

theorem osc_pf [Nonempty Ω] (P : Matrix Ω Ω ℝ) (hP : IsStochastic P) (g : Ω → ℝ) :
    LowTempGlauber.osc (pf P g) ≤ LowTempGlauber.osc g := by
  unfold LowTempGlauber.osc
  have hb : BddAbove (Set.range g) := (Set.finite_range g).bddAbove
  have hb' : BddBelow (Set.range g) := (Set.finite_range g).bddBelow
  have hup : ∀ x, pf P g x ≤ ⨆ y, g y := by
    intro x
    calc pf P g x ≤ ∑ y, P x y * (⨆ z, g z) :=
          Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (le_ciSup hb y) (hP.1 x y))
      _ = _ := by rw [← Finset.sum_mul, hP.2 x, one_mul]
  have hlo : ∀ x, ⨅ y, g y ≤ pf P g x := by
    intro x
    calc (⨅ z, g z) = ∑ y, P x y * (⨅ z, g z) := by rw [← Finset.sum_mul, hP.2 x, one_mul]
      _ ≤ pf P g x :=
          Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (ciInf_le hb' y) (hP.1 x y))
  have hb2 : BddAbove (Set.range (pf P g)) := (Set.finite_range _).bddAbove
  have hb2' : BddBelow (Set.range (pf P g)) := (Set.finite_range _).bddBelow
  have a1 : (⨆ x, pf P g x) ≤ ⨆ y, g y := ciSup_le hup
  have a2 : (⨅ y, g y) ≤ ⨅ x, pf P g x := le_ciInf hlo
  linarith

theorem osc_pow [Nonempty Ω] (P : Matrix Ω Ω ℝ) (hP : IsStochastic P) (f : Ω → ℝ) (t : ℕ) :
    LowTempGlauber.osc (pf (P ^ t) f) ≤ LowTempGlauber.osc f := by
  induction t with
  | zero => rw [pf_pow_zero]
  | succ t ih => rw [pf_pow_succ]; exact (osc_pf P hP _).trans ih

theorem var_iter [Nonempty Ω] (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) (h1 : ∑ x, π x = 1) (hπ : ∀ x, 0 ≤ π x)
    (hP : IsStochastic P) (hrev : DetailedBalance P π)
    (hspec : ∀ f : Ω → ℝ, 0 ≤ ip π f (pf P f)) (A b : ℝ) (hA : 1 ≤ A) (hb : 0 < b)
    (hwp : LowTempGlauber.IsWeakPoincare P π A b) (f : Ω → ℝ) (t : ℕ) :
    LowTempGlauber.variance π (pf (P ^ t) f) ≤
      Real.exp (-(t : ℝ) / A) * LowTempGlauber.variance π f + b * LowTempGlauber.osc f ^ 2 := by
  set c := 1 - 1 / A with hc
  have hA0 : 0 < A := by linarith
  have hc0 : 0 ≤ c := by
    rw [hc, sub_nonneg, div_le_one hA0]; exact hA
  have hc1 : c ≤ 1 := by rw [hc]; have : 0 < 1 / A := by positivity
                         linarith
  have step : ∀ t, LowTempGlauber.variance π (pf (P ^ (t+1)) f) ≤
      c * LowTempGlauber.variance π (pf (P ^ t) f) + b / A * LowTempGlauber.osc f ^ 2 := by
    intro t
    rw [pf_pow_succ]
    set g := pf (P ^ t) f
    have h1' := var_pf P π h1 hπ hP hrev hspec g
    have h2 := hwp g
    have h3 : LowTempGlauber.osc g ^ 2 ≤ LowTempGlauber.osc f ^ 2 :=
      pow_le_pow_left₀ (osc_nonneg g) (osc_pow P hP f t) 2
    have h4 : LowTempGlauber.variance π g - b * LowTempGlauber.osc f ^ 2 ≤
        A * LowTempGlauber.dirichlet P π g := by nlinarith [h2, h3, hb]
    have h5 : (LowTempGlauber.variance π g - b * LowTempGlauber.osc f ^ 2) / A ≤
        LowTempGlauber.dirichlet P π g := by
      rw [div_le_iff₀ hA0]; linarith
    have e : c * LowTempGlauber.variance π g + b / A * LowTempGlauber.osc f ^ 2 =
        LowTempGlauber.variance π g - (LowTempGlauber.variance π g - b * LowTempGlauber.osc f ^ 2) / A := by
      rw [hc]; field_simp; ring
    rw [e]; linarith
  have claim : ∀ t, LowTempGlauber.variance π (pf (P ^ t) f) ≤
      c ^ t * LowTempGlauber.variance π f + b * (1 - c ^ t) * LowTempGlauber.osc f ^ 2 := by
    intro t
    induction t with
    | zero => rw [pf_pow_zero]; simp
    | succ t ih =>
      have := step t
      have h6 : c * LowTempGlauber.variance π (pf (P ^ t) f) ≤
          c * (c ^ t * LowTempGlauber.variance π f + b * (1 - c ^ t) * LowTempGlauber.osc f ^ 2) :=
        mul_le_mul_of_nonneg_left ih hc0
      have e : c * (c ^ t * LowTempGlauber.variance π f + b * (1 - c ^ t) * LowTempGlauber.osc f ^ 2)
          + b / A * LowTempGlauber.osc f ^ 2 =
          c ^ (t+1) * LowTempGlauber.variance π f + b * (1 - c ^ (t+1)) * LowTempGlauber.osc f ^ 2 := by
        have : b / A = b * (1 - c) := by rw [hc]; field_simp; ring
        rw [this]; ring
      linarith
  have hct : c ^ t ≤ Real.exp (-(t : ℝ) / A) := by
    have : c ≤ Real.exp (-1 / A) := by
      have := Real.add_one_le_exp (-1 / A)
      rw [hc]; rw [neg_div] at this ⊢; linarith
    calc c ^ t ≤ Real.exp (-1 / A) ^ t := pow_le_pow_left₀ hc0 this t
      _ = Real.exp (-(t:ℝ) / A) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
  have hv0 := var_nonneg π hπ f
  have hct0 : 0 ≤ c ^ t := pow_nonneg hc0 t
  have hct1 : c ^ t ≤ 1 := pow_le_one₀ hc0 hc1
  have := claim t
  have h7 : c ^ t * LowTempGlauber.variance π f ≤ Real.exp (-(t : ℝ) / A) * LowTempGlauber.variance π f :=
    mul_le_mul_of_nonneg_right hct hv0
  have h8 : b * (1 - c ^ t) * LowTempGlauber.osc f ^ 2 ≤ b * LowTempGlauber.osc f ^ 2 := by
    have : 0 ≤ b * c ^ t * LowTempGlauber.osc f ^ 2 := by positivity
    nlinarith
  linarith


theorem cs_ip (π : Ω → ℝ) (hπ : ∀ x, 0 ≤ π x) (a b : Ω → ℝ) :
    ip π a b ^ 2 ≤ ip π a a * ip π b b := by
  have key : ∀ t : ℝ, 0 ≤ ip π b b * (t * t) + (2 * ip π a b) * t + ip π a a := by
    intro t
    have h := ip_nonneg π hπ (fun x => a x + t * b x)
    rw [ip_add_smul, ip_add_smul', ip_add_smul', ip_comm π b a] at h
    nlinarith [h]
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith [this]

theorem stat_pow (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) (hP : IsStochastic P) (hrev : DetailedBalance P π)
    (f : Ω → ℝ) (t : ℕ) : ∑ x, π x * pf (P ^ t) f x = ∑ x, π x * f x := by
  induction t with
  | zero => rw [pf_pow_zero]
  | succ t ih => rw [pf_pow_succ, stat_pf P π hP hrev, ih]

theorem chi_bound (π ν u : Ω → ℝ) (hπ : ∀ x, 0 ≤ π x) (h1 : ∑ x, π x = 1)
    (hν : ∑ x, ν x = 1) (hz : ∀ x, π x = 0 → ν x = 0) :
    (∑ x, ν x * u x - ∑ x, π x * u x) ^ 2 ≤
      LowTempGlauber.chiSq ν π * LowTempGlauber.variance π u := by
  have hh : ∀ x, π x * (ν x / π x) = ν x := by
    intro x
    by_cases h : π x = 0
    · rw [h, hz x h]; simp
    · field_simp
  set m := ∑ x, π x * u x with hm
  set a : Ω → ℝ := fun x => ν x / π x - 1 with ha
  set bb : Ω → ℝ := fun x => u x - m with hbb
  have hsa : ∑ x, π x * a x = 0 := by
    have : ∀ x, π x * a x = ν x - π x := fun x => by
      simp only [ha]; rw [mul_sub, hh x]; ring
    simp [this, Finset.sum_sub_distrib, hν, h1]
  have e1 : ∑ x, ν x * u x - m = ip π a bb := by
    unfold ip
    have : ∀ x, π x * a x * bb x = ν x * u x - π x * u x - m * (π x * a x) := fun x => by
      simp only [ha, hbb]
      have := hh x
      have e : π x * (ν x / π x - 1) = ν x - π x := by rw [mul_sub, this]; ring
      calc π x * (ν x / π x - 1) * (u x - m) = (π x * (ν x / π x - 1)) * (u x - m) := by ring
        _ = _ := by rw [e]; have := hh x; ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hsa, hm]
    ring
  have e2 : ip π a a = LowTempGlauber.chiSq ν π := by
    unfold ip LowTempGlauber.chiSq
    exact Finset.sum_congr rfl (fun x _ => by simp only [ha]; ring)
  have e3 : ip π bb bb = LowTempGlauber.variance π u := by
    rw [var_ip π h1]
    unfold ip
    have : ∀ x, π x * bb x * bb x = π x * u x * u x - 2 * m * (π x * u x) + m ^ 2 * π x := fun x => by
      simp only [hbb]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hm, h1]
    ring
  rw [e1, ← e2, ← e3]
  exact cs_ip π hπ a bb


theorem chi_nonneg (π ν : Ω → ℝ) (hπ : ∀ x, 0 ≤ π x) : 0 ≤ LowTempGlauber.chiSq ν π :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (hπ x) (sq_nonneg _))

theorem sum_ind (μ : Ω → ℝ) (A : Finset Ω) :
    ∑ x ∈ A, μ x = ∑ x, μ x * (if x ∈ A then (1:ℝ) else 0) := by
  simp [mul_ite, Finset.sum_ite_mem]

theorem tv_bound (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) (hπd : IsDist π) (hP : IsStochastic P)
    (hrev : DetailedBalance P π) (hspec : ∀ f : Ω → ℝ, 0 ≤ ip π f (pf P f))
    (A b : ℝ) (hA : 1 ≤ A) (hb : 0 < b) (hwp : LowTempGlauber.IsWeakPoincare P π A b)
    (ν : Ω → ℝ) (hν : IsDist ν) (hz : ∀ x, π x = 0 → ν x = 0) (t : ℕ) :
    tvDist (Matrix.vecMul ν (P ^ t)) π ≤
      Real.sqrt (LowTempGlauber.chiSq ν π) * Real.sqrt (Real.exp (-(t : ℝ) / A) / 4 + b) := by
  have h1 := hπd.2
  have hπ := hπd.1
  have : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at h1
  unfold tvDist
  apply ciSup_le
  intro S
  set f : Ω → ℝ := fun x => if x ∈ S then 1 else 0 with hf
  have hμ : ∑ x ∈ S, Matrix.vecMul ν (P ^ t) x = ∑ x, ν x * pf (P ^ t) f x := by
    rw [sum_ind]
    unfold pf
    simp only [Matrix.vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    simp only [hf]; ring
  have hπ' : ∑ x ∈ S, π x = ∑ x, π x * pf (P ^ t) f x := by
    rw [stat_pow P π hP hrev f t, sum_ind]
  have hcs := chi_bound π ν (pf (P ^ t) f) hπ h1 hν.2 hz
  rw [← hμ, ← hπ'] at hcs
  -- bound the variance
  have hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x => by simp only [hf]; split_ifs <;> simp
  have hff : ∀ x, f x * f x = f x := fun x => by simp only [hf]; split_ifs <;> simp
  have hs : ∑ x, π x * f x = ∑ x ∈ S, π x := (sum_ind π S).symm
  have hs0 : 0 ≤ ∑ x ∈ S, π x := Finset.sum_nonneg (fun x _ => hπ x)
  have hvf : LowTempGlauber.variance π f ≤ 1 / 4 := by
    rw [var_ip π h1]
    have : ip π f f = ∑ x ∈ S, π x := by
      rw [← hs]; unfold ip
      exact Finset.sum_congr rfl (fun x _ => by rw [mul_assoc, hff])
    rw [this, hs]
    nlinarith [sq_nonneg (∑ x ∈ S, π x - 1/2)]
  have hosc : LowTempGlauber.osc f ^ 2 ≤ 1 := by
    have hb1 : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
    have hb2 : BddBelow (Set.range f) := (Set.finite_range f).bddBelow
    have u1 : (⨆ x, f x) ≤ 1 := ciSup_le (fun x => (hf01 x).2)
    have u2 : 0 ≤ ⨅ x, f x := le_ciInf (fun x => (hf01 x).1)
    have := osc_nonneg f
    unfold LowTempGlauber.osc at this ⊢
    nlinarith
  have hV := var_iter P π h1 hπ hP hrev hspec A b hA hb hwp f t
  have hexp : 0 ≤ Real.exp (-(t : ℝ) / A) := (Real.exp_pos _).le
  have hV' : LowTempGlauber.variance π (pf (P ^ t) f) ≤ Real.exp (-(t : ℝ) / A) / 4 + b := by
    have := mul_le_mul_of_nonneg_left hvf hexp
    have := mul_le_mul_of_nonneg_left hosc hb.le
    nlinarith
  have hχ := chi_nonneg π ν hπ
  have hbound : (∑ x ∈ S, Matrix.vecMul ν (P ^ t) x - ∑ x ∈ S, π x) ^ 2 ≤
      LowTempGlauber.chiSq ν π * (Real.exp (-(t : ℝ) / A) / 4 + b) := by
    exact hcs.trans (mul_le_mul_of_nonneg_left hV' hχ)
  rw [← Real.sqrt_mul hχ]
  exact Real.abs_le_sqrt hbound

end LowTempGlauber.Dev.L4

namespace LowTempGlauber

open MarkovMixing in
theorem chk_lemma_4 {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : Matrix Ω Ω ℝ) (π : Ω → ℝ)
    (A R b : ℝ) (hA : 1 ≤ A) (hR : 1 ≤ R) (hb : 0 < b)
    (hP : IsStochastic P) (hπ : IsDist π) (hrev : DetailedBalance P π)
    (hspec : SKWeakPoincare.HasNonnegSpectrum π P) (hwp : IsWeakPoincare P π A b) :
    (∀ σ : Ω → ℝ, IsDist σ → (∀ x, σ x ≤ R * π x) → ∀ t : ℕ,
      tvDist (Matrix.vecMul σ (P ^ t)) π ≤ R * (Real.exp (-(t : ℝ) / (2 * A)) + Real.sqrt b)) ∧
    (∀ ν : Ω → ℝ, IsDist ν → (∀ x, π x = 0 → ν x = 0) → ∀ t : ℕ,
      tvDist (Matrix.vecMul ν (P ^ t)) π ≤
        Real.sqrt (chiSq ν π) * Real.sqrt (Real.exp (-(t : ℝ) / A) / 4 + b)) := by
  have hsp : ∀ f : Ω → ℝ, 0 ≤ Dev.L4.ip π f (Dev.L4.pf P f) := hspec
  refine ⟨?_, fun ν hν hz t => Dev.L4.tv_bound P π hπ hP hrev hsp A b hA hb hwp ν hν hz t⟩
  intro σ hσ hle t
  have hz : ∀ x, π x = 0 → σ x = 0 := fun x hx => by
    have := hle x; have := hσ.1 x; rw [hx] at *; linarith
  have h := Dev.L4.tv_bound P π hπ hP hrev hsp A b hA hb hwp σ hσ hz t
  refine h.trans ?_
  have hχ : chiSq σ π ≤ R - 1 := by
    have term : ∀ x, π x * (σ x / π x - 1) ^ 2 ≤ (R - 2) * σ x + π x := by
      intro x
      by_cases h0 : π x = 0
      · rw [h0, hz x h0]; simp
      · have hp : 0 < π x := lt_of_le_of_ne (hπ.1 x) (Ne.symm h0)
        have hs : σ x = π x * (σ x / π x) := by field_simp
        set h := σ x / π x with hh
        have hh0 : 0 ≤ h := div_nonneg (hσ.1 x) hp.le
        have hhR : h ≤ R := by
          rw [hh, div_le_iff₀ hp]; exact hle x
        rw [hs]
        have : (R - 2) * (π x * h) + π x - π x * (h - 1) ^ 2 = π x * (h * (R - h)) := by ring
        have : 0 ≤ π x * (h * (R - h)) := by
          apply mul_nonneg hp.le (mul_nonneg hh0 (by linarith))
        nlinarith
    unfold chiSq
    calc _ ≤ ∑ x, ((R - 2) * σ x + π x) := Finset.sum_le_sum (fun x _ => term x)
      _ = R - 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hσ.2, hπ.2]; ring
  have hA0 : 0 < A := by linarith
  have e1 : Real.sqrt (Real.exp (-(t : ℝ) / A) / 4 + b) ≤
      Real.exp (-(t : ℝ) / (2 * A)) + Real.sqrt b := by
    have hx : Real.exp (-(t : ℝ) / A) = Real.exp (-(t : ℝ) / (2 * A)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; field_simp; ring
    rw [hx]
    apply Real.sqrt_le_iff.mpr
    have := Real.exp_pos (-(t : ℝ) / (2 * A))
    have := Real.sqrt_nonneg b
    have := Real.sq_sqrt hb.le
    constructor
    · positivity
    · nlinarith [mul_nonneg (Real.exp_pos (-(t : ℝ) / (2 * A))).le (Real.sqrt_nonneg b)]
  have e2 : Real.sqrt (chiSq σ π) ≤ R := by
    calc Real.sqrt (chiSq σ π) ≤ Real.sqrt (R ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = R := Real.sqrt_sq (by linarith)
  exact mul_le_mul e2 e1 (Real.sqrt_nonneg _) (by linarith)

end LowTempGlauber
end

theorem solution : type_of% @LowTempGlauber.chk_lemma_4 := @LowTempGlauber.chk_lemma_4
