-- Prove2me | solution 1 for SKWeakPoincare.lemma_6_7
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T17:31:40.819261+00:00
-- url     : https://prove2.me/submissions/7a3ca529-5102-4210-8751-7f4e9d0cb5bb

import Mathlib
import Definitions.hex_8e.hex_a2.Def_SKWeakPoincare_fMean
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SKWPproof
open SKWeakPoincare

section
variable {α : Type*} [Fintype α] [DecidableEq α]

def ip (μ f g : α → ℝ) : ℝ := ∑ x, μ x * f x * g x

lemma vecMul_stat {μ : α → ℝ} {P : Matrix α α ℝ} (hS : IsStochastic P) (hR : IsReversible μ P) :
    ∀ y, ∑ x, μ x * P x y = μ y := by
  intro y
  calc ∑ x, μ x * P x y = ∑ x, μ y * P y x := Finset.sum_congr rfl (fun x _ => hR x y)
    _ = μ y := by rw [← Finset.mul_sum, hS.2 y, mul_one]

lemma mulVec_def (P : Matrix α α ℝ) (f : α → ℝ) (x : α) :
    P.mulVec f x = ∑ y, P x y * f y := rfl

lemma mean_mulVec {μ : α → ℝ} {P : Matrix α α ℝ} (hcol : ∀ y, ∑ x, μ x * P x y = μ y)
    (f : α → ℝ) : ∑ x, μ x * P.mulVec f x = ∑ x, μ x * f x := by
  simp only [mulVec_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  calc ∑ x, μ x * (P x y * f y) = (∑ x, μ x * P x y) * f y := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun x _ => by ring)
    _ = μ y * f y := by rw [hcol y]

lemma ip_symm {μ : α → ℝ} {P : Matrix α α ℝ} (hR : IsReversible μ P) (f g : α → ℝ) :
    ip μ f (P.mulVec g) = ip μ (P.mulVec f) g := by
  unfold ip
  simp only [mulVec_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
  have := hR x y
  calc μ x * f x * (P x y * g y) = (μ x * P x y) * f x * g y := by ring
    _ = (μ y * P y x) * f x * g y := by rw [this]
    _ = μ y * (P y x * f x) * g y := by ring

lemma jensen {p f : α → ℝ} (hp : ∀ y, 0 ≤ p y) (h1 : ∑ y, p y = 1) :
    (∑ y, p y * f y) ^ 2 ≤ ∑ y, p y * f y ^ 2 := by
  have := (Even.convexOn_pow (n := 2) ⟨1, rfl⟩).map_sum_le (t := Finset.univ) (w := p) (p := f) (fun i _ => hp i)
    (by simpa using h1) (fun i _ => Set.mem_univ _)
  simpa [smul_eq_mul] using this

lemma contraction {μ : α → ℝ} {P : Matrix α α ℝ} (hμ : ∀ x, 0 ≤ μ x) (hS : IsStochastic P)
    (hcol : ∀ y, ∑ x, μ x * P x y = μ y) (f : α → ℝ) :
    ip μ (P.mulVec f) (P.mulVec f) ≤ ip μ f f := by
  unfold ip
  have h1 : ∀ x, P.mulVec f x * P.mulVec f x ≤ ∑ y, P x y * f y ^ 2 := by
    intro x
    rw [← sq]
    simpa [mulVec_def] using jensen (p := P x) (f := f) (hS.1 x) (hS.2 x)
  calc ∑ x, μ x * P.mulVec f x * P.mulVec f x
      = ∑ x, μ x * (P.mulVec f x * P.mulVec f x) := Finset.sum_congr rfl (fun x _ => by ring)
    _ ≤ ∑ x, μ x * ∑ y, P x y * f y ^ 2 :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h1 x) (hμ x))
    _ = ∑ y, (∑ x, μ x * P x y) * f y ^ 2 := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => by ring))
    _ = ∑ x, μ x * f x * f x := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [hcol y]; ring

lemma ip_nonneg {μ : α → ℝ} (hμ : ∀ x, 0 ≤ μ x) (f : α → ℝ) : 0 ≤ ip μ f f :=
  Finset.sum_nonneg (fun x _ => by
    have := mul_nonneg (hμ x) (mul_self_nonneg (f x)); linarith)

/-- key: ⟨g,Pg⟩ ≥ ‖Pg‖² -/
lemma key {μ : α → ℝ} {P : Matrix α α ℝ} (hμ : ∀ x, 0 ≤ μ x) (hS : IsStochastic P)
    (hR : IsReversible μ P) (hN : HasNonnegSpectrum μ P) (g : α → ℝ) :
    ip μ (P.mulVec g) (P.mulVec g) ≤ ip μ g (P.mulVec g) := by
  have hcol := vecMul_stat hS hR
  obtain ⟨w, hw⟩ : ∃ w, P.mulVec g = w := ⟨_, rfl⟩
  rw [hw]
  have hN' : ∀ f, 0 ≤ ip μ f (P.mulVec f) := fun f => by
    have := hN f; simpa [ip, mulVec_def] using this
  have ha0 : 0 ≤ ip μ g w := by have := hN' g; rwa [hw] at this
  have hn0 : 0 ≤ ip μ w w := ip_nonneg hμ w
  have hQww : ip μ w (P.mulVec w) ≤ ip μ w w := by
    have hc := contraction hμ hS hcol w
    have : ip μ w (P.mulVec w) ≤ (ip μ w w + ip μ (P.mulVec w) (P.mulVec w)) / 2 := by
      unfold ip
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_le_sum (fun x _ => ?_)
      have := mul_nonneg (hμ x) (sq_nonneg (w x - P.mulVec w x))
      nlinarith
    linarith
  have hQgw : ip μ g (P.mulVec w) = ip μ w w := by
    rw [ip_symm hR g w, hw]
  have hquad : ∀ t : ℝ, 0 ≤ ip μ w (P.mulVec w) * (t * t) + (2 * ip μ w w) * t + ip μ g w := by
    intro t
    have h := hN' (fun x => g x + t * w x)
    have lin : P.mulVec (fun x => g x + t * w x) = fun x => w x + t * P.mulVec w x := by
      funext x
      have e1 : P.mulVec g x = w x := by rw [hw]
      simp only [mulVec_def, mul_add, Finset.sum_add_distrib] at e1 ⊢
      rw [e1, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun y _ => by ring)
    rw [lin] at h
    have s2 : ip μ w g = ip μ g w := by
      unfold ip; exact Finset.sum_congr rfl (fun x _ => by ring)
    have s3 : ip μ w (P.mulVec g) = ip μ w w := by rw [hw]
    have e : ip μ (fun x => g x + t * w x) (fun x => w x + t * P.mulVec w x)
        = ip μ g w + 2 * t * ip μ w w + t ^ 2 * ip μ w (P.mulVec w) := by
      have : ip μ (fun x => g x + t * w x) (fun x => w x + t * P.mulVec w x)
          = ip μ g w + t * ip μ g (P.mulVec w) + t * ip μ w w + t ^ 2 * ip μ w (P.mulVec w) := by
        unfold ip
        have : ∑ x, μ x * (g x + t * w x) * (w x + t * P.mulVec w x)
            = ∑ x, (μ x * g x * w x + t * (μ x * g x * P.mulVec w x)
              + t * (μ x * w x * w x) + t ^ 2 * (μ x * w x * P.mulVec w x)) :=
          Finset.sum_congr rfl (fun x _ => by ring)
        rw [this]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [this, hQgw]; ring
    nlinarith [h, e]
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  have h1 : ip μ w w * ip μ w w ≤ ip μ w (P.mulVec w) * ip μ g w := by nlinarith
  by_contra hlt
  push_neg at hlt
  have hnpos : 0 < ip μ w w := by linarith
  have h2 := mul_le_mul_of_nonneg_right hQww ha0
  nlinarith

noncomputable def gseq (P : Matrix α α ℝ) (h : α → ℝ) : ℕ → α → ℝ
  | 0 => h
  | k + 1 => P.mulVec (gseq P h k)

lemma gseq_bounds {P : Matrix α α ℝ} (hS : IsStochastic P) {h : α → ℝ} {B : ℝ}
    (h0 : ∀ x, 0 ≤ h x) (hB : ∀ x, h x ≤ B) (k : ℕ) : ∀ x, 0 ≤ gseq P h k x ∧ gseq P h k x ≤ B := by
  induction k with
  | zero => intro x; exact ⟨h0 x, hB x⟩
  | succ k ih =>
    intro x
    simp only [gseq, mulVec_def]
    constructor
    · exact Finset.sum_nonneg (fun y _ => mul_nonneg (hS.1 x y) (ih y).1)
    · calc ∑ y, P x y * gseq P h k y ≤ ∑ y, P x y * B :=
            Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (ih y).2 (hS.1 x y))
        _ = B := by rw [← Finset.sum_mul, hS.2 x, one_mul]

lemma gseq_mean {μ : α → ℝ} {P : Matrix α α ℝ} (hcol : ∀ y, ∑ x, μ x * P x y = μ y)
    {h : α → ℝ} (k : ℕ) : ∑ x, μ x * gseq P h k x = ∑ x, μ x * h x := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [gseq]; rw [mean_mulVec hcol, ih]

lemma osc_le {B : ℝ} (f : α → ℝ) [Nonempty α] (h : ∀ x, 0 ≤ f x ∧ f x ≤ B) : fOsc f ^ 2 ≤ B ^ 2 := by
  unfold fOsc
  obtain ⟨x0⟩ := ‹Nonempty α›
  have h1 : Finset.univ.sup' Finset.univ_nonempty f ≤ B :=
    Finset.sup'_le _ _ (fun x _ => (h x).2)
  have h2 : 0 ≤ Finset.univ.inf' Finset.univ_nonempty f :=
    Finset.le_inf' _ _ (fun x _ => (h x).1)
  have h3 : f x0 ≤ Finset.univ.sup' Finset.univ_nonempty f := Finset.le_sup' f (Finset.mem_univ x0)
  have h4 : Finset.univ.inf' Finset.univ_nonempty f ≤ f x0 := Finset.inf'_le f (Finset.mem_univ x0)
  have := (h x0).1
  have := (h x0).2
  nlinarith

lemma var_eq {μ f : α → ℝ} (h1 : ∑ x, μ x = 1) (hm : ∑ x, μ x * f x = 1) :
    fVar μ f = ip μ f f - 1 := by
  unfold fVar fMean ip
  have : fMean μ f = 1 := hm
  rw [show (∑ x, μ x * f x) = 1 from hm]
  have e : ∑ x, μ x * (f x - 1) ^ 2 = ∑ x, μ x * f x * f x - 2 * ∑ x, μ x * f x + ∑ x, μ x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [e, hm, h1]; ring

lemma dirichlet_eq {μ : α → ℝ} {P : Matrix α α ℝ} (f : α → ℝ) :
    fDirichlet μ P f = ip μ f f - ip μ f (P.mulVec f) := by
  unfold fDirichlet ip
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun x _ => by simp only [mulVec_def]; ring)


lemma vecMul_pow_eq {μ ν0 : α → ℝ} {P : Matrix α α ℝ} (hR : IsReversible μ P) {h : α → ℝ}
    (hh : ∀ x, μ x * h x = ν0 x) (k : ℕ) :
    Matrix.vecMul ν0 (P ^ k) = fun y => μ y * gseq P h k y := by
  induction k with
  | zero =>
    funext y; simp only [pow_zero, Matrix.vecMul_one, gseq]; exact (hh y).symm
  | succ k ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih]
    funext y
    simp only [Matrix.vecMul, dotProduct, gseq, mulVec_def, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have := hR x y
    calc μ x * gseq P h k x * P x y = (μ x * P x y) * gseq P h k x := by ring
      _ = (μ y * P y x) * gseq P h k x := by rw [this]
      _ = _ := by ring

lemma stage [Nonempty α] {μ ν0 : α → ℝ} {P : Matrix α α ℝ} {A B δ : ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν0) (hS : IsStochastic P) (hR : IsReversible μ P)
    (hN : HasNonnegSpectrum μ P) (hW : IsWarm ν0 μ B) (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    (hP : ∀ f : α → ℝ, fVar μ f ≤ A * fDirichlet μ P f + δ * fOsc f ^ 2) (k : ℕ) :
    fTV (Matrix.vecMul ν0 (P ^ k)) μ ≤
      (1 / 2) * Real.sqrt (Real.exp (-((k : ℝ) / A)) * (B - 1) + δ * B ^ 2) := by
  have hcol := vecMul_stat hS hR
  have hB1 : 1 ≤ B := by
    have : ∑ x, ν0 x ≤ ∑ x, B * μ x := Finset.sum_le_sum (fun x _ => hW x)
    rw [← Finset.mul_sum, hμ.2, hν.2] at this; linarith
  set h : α → ℝ := fun x => ν0 x / μ x with hhdef
  have hh : ∀ x, μ x * h x = ν0 x := by
    intro x
    by_cases h0 : μ x = 0
    · have := hW x; have := hν.1 x; rw [h0] at *; simp only [mul_zero] at *; simp [h0]; linarith
    · simp only [hhdef]; field_simp
  have h0 : ∀ x, 0 ≤ h x := fun x => div_nonneg (hν.1 x) (hμ.1 x)
  have hBd : ∀ x, h x ≤ B := by
    intro x
    by_cases h0 : μ x = 0
    · simp [hhdef, h0]; linarith
    · have hpos : 0 < μ x := lt_of_le_of_ne (hμ.1 x) (Ne.symm h0)
      simp only [hhdef]; rw [div_le_iff₀ hpos]; exact hW x
  have hbd := gseq_bounds hS h0 hBd
  have hmean : ∀ k, ∑ x, μ x * gseq P h k x = 1 := by
    intro k; rw [gseq_mean hcol]
    simp only [hh]; exact hν.2
  have hW0 : ip μ h h - 1 ≤ B - 1 := by
    have : ip μ h h ≤ B := by
      unfold ip
      calc ∑ x, μ x * h x * h x = ∑ x, ν0 x * h x := Finset.sum_congr rfl (fun x _ => by rw [hh])
        _ ≤ ∑ x, ν0 x * B := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hBd x) (hν.1 x))
        _ = B := by rw [← Finset.sum_mul, hν.2, one_mul]
    linarith
  -- recursion
  have hrec : ∀ k, ip μ (gseq P h k) (gseq P h k) - 1 ≤
      A * ((ip μ (gseq P h k) (gseq P h k) - 1) - (ip μ (gseq P h (k+1)) (gseq P h (k+1)) - 1))
        + δ * B ^ 2 := by
    intro k
    have h1 := hP (gseq P h k)
    rw [var_eq hμ.2 (hmean k), dirichlet_eq] at h1
    have hk := key hμ.1 hS hR hN (gseq P h k)
    have hosc := osc_le (B := B) (gseq P h k) (hbd k)
    have : ip μ (gseq P h (k+1)) (gseq P h (k+1)) = ip μ (P.mulVec (gseq P h k)) (P.mulVec (gseq P h k)) := rfl
    rw [this]
    have hδo : δ * fOsc (gseq P h k) ^ 2 ≤ δ * B ^ 2 := mul_le_mul_of_nonneg_left hosc hδ
    have : A * (ip μ (gseq P h k) (gseq P h k) - ip μ (gseq P h k) (P.mulVec (gseq P h k))) ≤
        A * (ip μ (gseq P h k) (gseq P h k) - ip μ (P.mulVec (gseq P h k)) (P.mulVec (gseq P h k))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  set r : ℝ := 1 - 1 / A with hr
  have hApos : 0 < A := by linarith
  have hr0 : 0 ≤ r := by
    rw [hr]; have : 1 / A ≤ 1 := by rw [div_le_one hApos]; exact hA
    linarith
  set c := δ * B ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hclosed : ∀ k, ip μ (gseq P h k) (gseq P h k) - 1 ≤
      r ^ k * (ip μ h h - 1) + c * (1 - r ^ k) := by
    intro k
    induction k with
    | zero => simp [gseq]
    | succ k ih =>
      have h1 := hrec k
      have hW' : ip μ (gseq P h (k+1)) (gseq P h (k+1)) - 1 ≤
          r * (ip μ (gseq P h k) (gseq P h k) - 1) + c * (1 - r) := by
        have e : A * (1 - r) = 1 := by rw [hr]; field_simp; ring
        have e2 : r = (A - 1) / A := by rw [hr]; field_simp
        rw [e2]
        have : (ip μ (gseq P h (k+1)) (gseq P h (k+1)) - 1) * A ≤
            (A - 1) * (ip μ (gseq P h k) (gseq P h k) - 1) + c := by nlinarith [h1]
        rw [show c * (1 - (A - 1) / A) = c / A by field_simp; ring]
        rw [show (A - 1) / A * (ip μ (gseq P h k) (gseq P h k) - 1) + c / A
            = ((A - 1) * (ip μ (gseq P h k) (gseq P h k) - 1) + c) / A by field_simp]
        rw [le_div_iff₀ hApos]; exact this
      have := mul_le_mul_of_nonneg_left ih hr0
      calc _ ≤ _ := hW'
        _ ≤ r * (r ^ k * (ip μ h h - 1) + c * (1 - r ^ k)) + c * (1 - r) := by linarith
        _ = r ^ (k+1) * (ip μ h h - 1) + c * (1 - r ^ (k+1)) := by ring
  have hrk : r ^ k ≤ Real.exp (-((k : ℝ) / A)) := by
    have : r ≤ Real.exp (-(1 / A)) := by
      have := Real.add_one_le_exp (-(1 / A)); rw [hr]; linarith
    calc r ^ k ≤ Real.exp (-(1 / A)) ^ k := pow_le_pow_left₀ hr0 this k
      _ = Real.exp (-((k : ℝ) / A)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
  have hWk : ip μ (gseq P h k) (gseq P h k) - 1 ≤ Real.exp (-((k : ℝ) / A)) * (B - 1) + c := by
    have h1 := hclosed k
    have hrk0 : 0 ≤ r ^ k := pow_nonneg hr0 k
    have a1 : r ^ k * (ip μ h h - 1) ≤ r ^ k * (B - 1) := mul_le_mul_of_nonneg_left hW0 hrk0
    have a2 : r ^ k * (B - 1) ≤ Real.exp (-((k : ℝ) / A)) * (B - 1) :=
      mul_le_mul_of_nonneg_right hrk (by linarith)
    have a3 : c * (1 - r ^ k) ≤ c := by nlinarith
    linarith
  -- TV bound
  have hv : fTV (Matrix.vecMul ν0 (P ^ k)) μ = (1/2) * ∑ y, μ y * |gseq P h k y - 1| := by
    rw [vecMul_pow_eq hR hh k]
    unfold fTV
    congr 1
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have : μ y * gseq P h k y - μ y = μ y * (gseq P h k y - 1) := by ring
    rw [this, abs_mul, abs_of_nonneg (hμ.1 y)]
  rw [hv]
  have hsq : ∑ y, μ y * (gseq P h k y - 1) ^ 2 = ip μ (gseq P h k) (gseq P h k) - 1 := by
    rw [← var_eq hμ.2 (hmean k)]; unfold fVar fMean; rw [hmean k]
  have hj := jensen (p := μ) (f := fun y => |gseq P h k y - 1|) hμ.1 hμ.2
  simp only [sq_abs] at hj
  rw [hsq] at hj
  have hnn : 0 ≤ ∑ y, μ y * |gseq P h k y - 1| :=
    Finset.sum_nonneg (fun y _ => mul_nonneg (hμ.1 y) (abs_nonneg _))
  have : ∑ y, μ y * |gseq P h k y - 1| ≤ Real.sqrt (Real.exp (-((k : ℝ) / A)) * (B - 1) + c) := by
    apply Real.le_sqrt_of_sq_le
    linarith
  linarith


lemma tv_triangle (a b c : α → ℝ) : fTV a c ≤ fTV a b + fTV b c := by
  unfold fTV
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun x _ => by
    have := abs_add_le (a x - b x) (b x - c x)
    simpa using this)

lemma tv_nonexp {P : Matrix α α ℝ} (hS : IsStochastic P) (a b : α → ℝ) :
    fTV (Matrix.vecMul a P) (Matrix.vecMul b P) ≤ fTV a b := by
  unfold fTV
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h1 : ∀ y, |Matrix.vecMul a P y - Matrix.vecMul b P y| ≤ ∑ x, |a x - b x| * P x y := by
    intro y
    have : Matrix.vecMul a P y - Matrix.vecMul b P y = ∑ x, (a x - b x) * P x y := by
      simp only [Matrix.vecMul, dotProduct, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
    rw [abs_mul, abs_of_nonneg (hS.1 x y)]
  calc ∑ y, |Matrix.vecMul a P y - Matrix.vecMul b P y|
      ≤ ∑ y, ∑ x, |a x - b x| * P x y := Finset.sum_le_sum (fun y _ => h1 y)
    _ = ∑ x, |a x - b x| * ∑ y, P x y := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun x _ => by rw [Finset.mul_sum])
    _ = ∑ x, |a x - b x| := Finset.sum_congr rfl (fun x _ => by rw [hS.2 x, mul_one])

lemma tv_nonexp_pow {P : Matrix α α ℝ} (hS : IsStochastic P) (a b : α → ℝ) (k : ℕ) :
    fTV (Matrix.vecMul a (P ^ k)) (Matrix.vecMul b (P ^ k)) ≤ fTV a b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
    exact (tv_nonexp hS _ _).trans ih

lemma stat_pow {μ : α → ℝ} {P : Matrix α α ℝ} (hS : IsStochastic P) (hR : IsReversible μ P)
    (k : ℕ) : Matrix.vecMul μ (P ^ k) = μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih]
    funext y
    simpa [Matrix.vecMul, dotProduct] using vecMul_stat hS hR y

theorem main [Nonempty α]
    (L : ℕ) (μ : ℕ → α → ℝ) (P : ℕ → Matrix α α ℝ) (A B δ : ℕ → ℝ) (k : ℕ → ℕ)
    (hμ : ∀ j ≤ L, IsLaw (μ j))
    (hP : ∀ j ∈ Finset.Icc 1 L,
      IsStochastic (P j) ∧ IsReversible (μ j) (P j) ∧ HasNonnegSpectrum (μ j) (P j) ∧
        IsWarm (μ (j - 1)) (μ j) (B j) ∧ 1 ≤ A j ∧ 0 ≤ δ j ∧
        ∀ f : α → ℝ, fVar (μ j) f ≤ A j * fDirichlet (μ j) (P j) f + δ j * fOsc f ^ 2) :
    fTV (chainRun (μ 0) P k L) (μ L) ≤
      (1 / 2) * ∑ j ∈ Finset.Icc 1 L,
        Real.sqrt (Real.exp (-((k j : ℝ) / A j)) * (B j - 1) + δ j * B j ^ 2) := by
  have claim : ∀ j, j ≤ L → fTV (chainRun (μ 0) P k j) (μ j) ≤
      (1 / 2) * ∑ i ∈ Finset.Icc 1 j,
        Real.sqrt (Real.exp (-((k i : ℝ) / A i)) * (B i - 1) + δ i * B i ^ 2) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [chainRun, fTV]
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      obtain ⟨hS, hR, hN, hW, hA, hδ, hPo⟩ := hP (j + 1) (Finset.mem_Icc.2 ⟨by omega, hj⟩)
      have hν := hμ j (by omega)
      have hm := hμ (j + 1) hj
      have hst := stage hm hν hS hR hN (by simpa using hW) hA hδ hPo (k (j + 1))
      -- ν_{j+1} = ν_j P^k
      have e : chainRun (μ 0) P k (j + 1) = Matrix.vecMul (chainRun (μ 0) P k j) (P (j + 1) ^ k (j + 1)) := rfl
      have t1 := tv_triangle (chainRun (μ 0) P k (j + 1))
        (Matrix.vecMul (μ j) (P (j + 1) ^ k (j + 1))) (μ (j + 1))
      have t2 := tv_nonexp_pow hS (chainRun (μ 0) P k j) (μ j) (k (j + 1))
      rw [← e] at t2
      rw [Finset.sum_Icc_succ_top (by omega)]
      linarith
  exact claim L le_rfl

end
end SKWPproof

theorem solution {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (L : ℕ) (μ : ℕ → α → ℝ) (P : ℕ → Matrix α α ℝ) (A B δ : ℕ → ℝ) (k : ℕ → ℕ)
    (hμ : ∀ j ≤ L, SKWeakPoincare.IsLaw (μ j))
    (hP : ∀ j ∈ Finset.Icc 1 L,
      SKWeakPoincare.IsStochastic (P j) ∧ SKWeakPoincare.IsReversible (μ j) (P j) ∧
        SKWeakPoincare.HasNonnegSpectrum (μ j) (P j) ∧
        SKWeakPoincare.IsWarm (μ (j - 1)) (μ j) (B j) ∧ 1 ≤ A j ∧ 0 ≤ δ j ∧
        ∀ f : α → ℝ, SKWeakPoincare.fVar (μ j) f ≤
          A j * SKWeakPoincare.fDirichlet (μ j) (P j) f + δ j * SKWeakPoincare.fOsc f ^ 2) :
    SKWeakPoincare.fTV (SKWeakPoincare.chainRun (μ 0) P k L) (μ L) ≤
      (1 / 2) * ∑ j ∈ Finset.Icc 1 L,
        Real.sqrt (Real.exp (-((k j : ℝ) / A j)) * (B j - 1) + δ j * B j ^ 2) :=
  SKWPproof.main L μ P A B δ k hμ hP
