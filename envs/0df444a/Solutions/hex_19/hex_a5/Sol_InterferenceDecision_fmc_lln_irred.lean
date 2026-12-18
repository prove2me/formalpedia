-- Prove2me | solution 1 for InterferenceDecision.fmc_lln_irred
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:34:14.432968+00:00
-- url     : https://prove2.me/submissions/f3b9a61c-ccc0-49ff-ad0a-35efd5a3af33

import Mathlib
import Definitions.hex_ce.hex_9e.Def_InterferenceDecision_FiniteChain
import Definitions.hex_f1.hex_b6.Def_InterferenceDecision_Basic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal Matrix

namespace IRRp
open InterferenceDecision

variable {S : Type*} [Fintype S] [DecidableEq S]

/-! ### Powers of a stochastic matrix -/

theorem pow_stoch {T : Matrix S S ℝ} (hT : IsStochastic T) (n : ℕ) : IsStochastic (T ^ n) := by
  induction n with
  | zero =>
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    · simp [Matrix.one_apply]
  | succ n ih =>
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih.1 _ _) (hT.1 _ _)
    · simp only [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hT.2, mul_one]
      exact ih.2 x

theorem inv_pow {T : Matrix S S ℝ} {φ : S → ℝ} (hφ : ∀ x', ∑ x, φ x * T x x' = φ x') (n : ℕ) :
    ∀ x', ∑ x, φ x * (T ^ n) x x' = φ x' := by
  induction n with
  | zero => intro x'; simp [Matrix.one_apply]
  | succ n ih =>
    intro x'
    simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, ih]
    exact hφ x'

theorem harm_pow {T : Matrix S S ℝ} {u : S → ℝ} (hu : T *ᵥ u = u) (n : ℕ) : (T ^ n) *ᵥ u = u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hu]

/-- Harmonic functions of an irreducible stochastic matrix are constant. -/
theorem harm_const [Nonempty S] {T : Matrix S S ℝ} (hT : IsStochastic T) (hirr : IsIrreducible T)
    {u : S → ℝ} (hu : T *ᵥ u = u) : ∀ y, u y = u (Classical.arbitrary S) := by
  obtain ⟨x0, -, hx0⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  have key : ∀ y, u y = u x0 := by
    intro y
    obtain ⟨n, hn⟩ := hirr x0 y
    have hP := pow_stoch hT n
    have h1 : u x0 = ∑ z, (T ^ n) x0 z * u z := by
      have := congrFun (harm_pow hu n) x0
      rw [← this]; rfl
    have h2 : ∑ z, (T ^ n) x0 z * (u x0 - u z) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP.2, one_mul]
      linarith
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ =>
      mul_nonneg (hP.1 x0 z) (sub_nonneg.2 (hx0 z (Finset.mem_univ _))))).1 h2 y
      (Finset.mem_univ _)
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h hn.ne'
    · linarith
  intro y; rw [key y, key (Classical.arbitrary S)]

/-! ### Invariant vectors -/

/-- If `v T = v` then `|v| T = |v|`. -/
theorem abs_inv {T : Matrix S S ℝ} (hT : IsStochastic T) {v : S → ℝ}
    (hv : ∀ x', ∑ x, v x * T x x' = v x') : ∀ x', ∑ x, |v x| * T x x' = |v x'| := by
  have hle : ∀ x', |v x'| ≤ ∑ x, |v x| * T x x' := by
    intro x'
    rw [← hv x']
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [abs_mul, abs_of_nonneg (hT.1 x x')]
  have hsum : ∑ x', (∑ x, |v x| * T x x' - |v x'|) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hT.2, mul_one]; ring
  intro x'
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sub_nonneg.2 (hle y))).1 hsum x'
    (Finset.mem_univ _)
  linarith

theorem pos_spread {T : Matrix S S ℝ} (hT : IsStochastic T) (hirr : IsIrreducible T)
    {v : S → ℝ} (hv0 : ∀ x, 0 ≤ v x) (hv : ∀ x', ∑ x, v x * T x x' = v x') {x : S}
    (hx : 0 < v x) : ∀ y, 0 < v y := by
  intro y
  obtain ⟨n, hn⟩ := hirr x y
  rw [← inv_pow hv n y]
  have hP := pow_stoch hT n
  calc 0 < v x * (T ^ n) x y := mul_pos hx hn
    _ ≤ ∑ z, v z * (T ^ n) z y :=
      Finset.single_le_sum (f := fun z => v z * (T ^ n) z y)
        (fun z _ => mul_nonneg (hv0 z) (hP.1 z y)) (Finset.mem_univ x)

theorem exists_stat [Nonempty S] {T : Matrix S S ℝ} (hT : IsStochastic T) :
    ∃ φ, IsStationaryDist T φ := by
  have hdet : (1 - T).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun _ => 1, fun h => ?_, ?_⟩
    · have := congrFun h (Classical.arbitrary S); simp at this
    · funext x
      simp [Matrix.sub_mulVec, Matrix.mulVec, dotProduct, Matrix.one_apply, hT.2 x]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  have hinv : ∀ x', ∑ x, v x * T x x' = v x' := by
    intro x'
    have := congrFun hv x'
    simp only [Matrix.vecMul_sub, Matrix.vecMul_one, Pi.sub_apply, Pi.zero_apply] at this
    simp only [Matrix.vecMul, dotProduct] at this
    linarith
  have ha := abs_inv hT hinv
  obtain ⟨x0, hx0⟩ : ∃ x, v x ≠ 0 := by
    by_contra h; push Not at h; exact hv0 (funext h)
  have hpos : 0 < ∑ x, |v x| :=
    lt_of_lt_of_le (abs_pos.2 hx0)
      (Finset.single_le_sum (f := fun x => |v x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x0))
  refine ⟨fun x => |v x| / ∑ y, |v y|, fun x => by positivity, ?_, fun x' => ?_⟩
  · rw [← Finset.sum_div]; exact div_self hpos.ne'
  · simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, ha]

theorem stat_unique [Nonempty S] {T : Matrix S S ℝ} (hT : IsStochastic T) (hirr : IsIrreducible T)
    {φ ψ : S → ℝ} (hφ : IsStationaryDist T φ) (hψ : IsStationaryDist T ψ) : φ = ψ := by
  set w : S → ℝ := fun x => φ x - ψ x with hw
  have hwinv : ∀ x', ∑ x, w x * T x x' = w x' := by
    intro x'; simp only [hw, sub_mul, Finset.sum_sub_distrib, hφ.2.2, hψ.2.2]
  have hwsum : ∑ x, w x = 0 := by simp [hw, Finset.sum_sub_distrib, hφ.2.1, hψ.2.1]
  -- the positive part is invariant
  have hpinv : ∀ x', ∑ x, ((|w x| + w x) / 2) * T x x' = (|w x'| + w x') / 2 := by
    intro x'
    simp only [div_mul_eq_mul_div, add_mul, ← Finset.sum_div, Finset.sum_add_distrib,
      abs_inv hT hwinv, hwinv]
  have hnp : ∀ x, w x ≤ 0 := by
    intro x
    by_contra hx; push Not at hx
    have hp : 0 < (|w x| + w x) / 2 := by rw [abs_of_pos hx]; linarith
    have hall := pos_spread hT hirr (v := fun x => (|w x| + w x) / 2)
      (fun y => by have := neg_abs_le (w y); linarith) hpinv hp
    have : ∀ y, 0 < w y := by
      intro y
      have h := hall y
      by_contra hy; push Not at hy
      rw [abs_of_nonpos hy] at h; linarith
    have : 0 < ∑ y, w y := Finset.sum_pos (fun y _ => this y) Finset.univ_nonempty
    linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun x _ => hnp x)).1 hwsum
  funext x
  have := hz x (Finset.mem_univ _)
  simp only [hw] at this; linarith

/-- Solution of the Poisson equation `h − T h = g` when `φ · g = 0`. -/
theorem poisson [Nonempty S] {T : Matrix S S ℝ} (hT : IsStochastic T) (hirr : IsIrreducible T)
    {φ : S → ℝ} (hφ : IsStationaryDist T φ) (g : S → ℝ) (hg : ∑ x, φ x * g x = 0) :
    ∃ h : S → ℝ, ∀ x, h x - (T *ᵥ h) x = g x := by
  set A : Matrix S S ℝ := 1 - T + Matrix.of (fun (_ : S) y => φ y) with hA
  have hAv : ∀ u : S → ℝ, ∀ x, (A *ᵥ u) x = u x - (T *ᵥ u) x + ∑ y, φ y * u y := by
    intro u x
    simp [hA, Matrix.mulVec, dotProduct, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Matrix.one_apply]
  have hφA : ∀ u : S → ℝ, ∑ x, φ x * (A *ᵥ u) x = ∑ x, φ x * u x := by
    intro u
    simp only [hAv, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have e1 : ∑ x, φ x * (T *ᵥ u) x = ∑ y, φ y * u y := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, hφ.2.2]
    rw [e1, ← Finset.sum_mul, hφ.2.1, one_mul]; ring
  have hdet : A.det ≠ 0 := by
    intro hd
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    have hphiu : ∑ x, φ x * u x = 0 := by
      rw [← hφA u, hu]; simp
    have harm : T *ᵥ u = u := by
      funext x
      have := hAv u x
      rw [hu, hphiu] at this
      simp at this; linarith
    have hc := harm_const hT hirr harm
    apply hu0
    funext y
    have : ∑ x, φ x * u x = u (Classical.arbitrary S) := by
      simp_rw [hc, ← Finset.sum_mul, hφ.2.1, one_mul]
    rw [hc y, ← this, hphiu]; rfl
  refine ⟨A⁻¹ *ᵥ g, fun x => ?_⟩
  have hAh : A *ᵥ (A⁻¹ *ᵥ g) = g := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec]
  have h0 : ∑ y, φ y * (A⁻¹ *ᵥ g) y = 0 := by rw [← hφA, hAh, hg]
  have := hAv (A⁻¹ *ᵥ g) x
  rw [hAh, h0] at this; linarith

/-! ### Path laws -/

/-- The path weight of `X₀, …, X_n` (`n + 1` states). -/
noncomputable def pw (μ : S → ℝ) (T : Matrix S S ℝ) (n : ℕ) (s : Fin (n + 1) → S) : ℝ :=
  μ (s 0) * ∏ j : Fin n, T (s (Fin.castSucc j)) (s (Fin.succ j))

theorem weight_eq (μ : S → ℝ) (T : Matrix S S ℝ) (n : ℕ) (s : Fin (n + 1) → S) :
    ((if h : 0 < n + 1 then μ (s ⟨0, h⟩) else 1) *
      ∏ i : Fin (n + 1), if h : (i : ℕ) + 1 < n + 1 then T (s i) (s ⟨i + 1, h⟩) else 1) =
      pw μ T n s := by
  unfold pw
  rw [dif_pos (Nat.succ_pos n), Fin.prod_univ_castSucc]
  simp only [Fin.val_last, lt_self_iff_false, dite_false, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [dif_pos (by simp)]
  rfl

theorem sum_split {n : ℕ} (F : (Fin (n + 2) → S) → ℝ) :
    ∑ s, F s = ∑ s : Fin (n + 1) → S, ∑ x, F (Fin.snoc s x) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) => S)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

theorem pw_snoc (μ : S → ℝ) (T : Matrix S S ℝ) (n : ℕ) (s : Fin (n + 1) → S) (x : S) :
    pw μ T (n + 1) (Fin.snoc s x) = pw μ T n s * T (s (Fin.last n)) x := by
  unfold pw
  rw [Fin.prod_univ_castSucc]
  have h0 : (Fin.snoc s x : Fin (n + 2) → S) 0 = s 0 := by
    have : (0 : Fin (n + 2)) = Fin.castSucc 0 := rfl
    rw [this, Fin.snoc_castSucc]
  rw [h0]
  simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
  have : ∀ j : Fin n, (Fin.snoc s x : Fin (n + 2) → S) (Fin.succ (Fin.castSucc j)) = s (Fin.succ j) := by
    intro j
    rw [← Fin.castSucc_fin_succ, Fin.snoc_castSucc]
  simp only [this]
  ring

theorem pw_nonneg {μ : S → ℝ} {T : Matrix S S ℝ} (hμ : IsProbVec μ) (hT : IsStochastic T) (n : ℕ)
    (s : Fin (n + 1) → S) : 0 ≤ pw μ T n s :=
  mul_nonneg (hμ.1 _) (Finset.prod_nonneg fun j _ => hT.1 _ _)

theorem pw_sum {μ : S → ℝ} {T : Matrix S S ℝ} (hμ : IsProbVec μ) (hT : IsStochastic T) (n : ℕ) :
    ∑ s, pw μ T n s = 1 := by
  induction n with
  | zero =>
    rw [← hμ.2]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) S) _ _ (fun s => ?_)
    simp [pw]
  | succ n ih =>
    rw [sum_split]
    simp_rw [pw_snoc, ← Finset.mul_sum, hT.2, mul_one]
    exact ih

/-! ### The martingale decomposition -/

section Mart
variable (T : Matrix S S ℝ) (h : S → ℝ)

/-- `M_n = ∑_{i<n} (h(X_{i+1}) − (T h)(X_i))`. -/
noncomputable def mart : (n : ℕ) → (Fin (n + 1) → S) → ℝ
  | 0, _ => 0
  | n + 1, s => mart n (Fin.init s) + (h (s (Fin.last (n + 1))) -
      (T *ᵥ h) (s (Fin.castSucc (Fin.last n))))

theorem mart_snoc (n : ℕ) (s : Fin (n + 1) → S) (x : S) :
    mart T h (n + 1) (Fin.snoc s x) = mart T h n s + (h x - (T *ᵥ h) (s (Fin.last n))) := by
  simp only [mart, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc]

theorem sum_decomp (g : S → ℝ) (hg : ∀ x, h x - (T *ᵥ h) x = g x) (n : ℕ) (s : Fin (n + 1) → S) :
    ∑ i, g (s i) = h (s 0) - (T *ᵥ h) (s (Fin.last n)) + mart T h n s := by
  induction n with
  | zero => simp [mart, ← hg]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have := ih (Fin.init s)
    simp only [Fin.init] at this
    rw [this]
    simp only [mart, ← hg, Fin.castSucc_zero]
    ring

end Mart

theorem inner_bound {T : Matrix S S ℝ} (hT : IsStochastic T) (h : S → ℝ) (H : ℝ)
    (hH : ∀ x, |h x| ≤ H) (hTH : ∀ x, |(T *ᵥ h) x| ≤ H) (y : S) (M : ℝ) :
    ∑ x, T y x * (M + (h x - (T *ᵥ h) y)) ^ 2 ≤ M ^ 2 + 4 * H ^ 2 := by
  have e : ∀ x, T y x * (M + (h x - (T *ᵥ h) y)) ^ 2 =
      M ^ 2 * T y x + 2 * M * (T y x * h x - T y x * (T *ᵥ h) y) +
        T y x * (h x - (T *ᵥ h) y) ^ 2 := fun x => by ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hT.2, mul_one, one_mul]
  have hTh : ∑ x, T y x * h x = (T *ᵥ h) y := rfl
  rw [hTh, sub_self, mul_zero, add_zero]
  have : ∑ x, T y x * (h x - (T *ᵥ h) y) ^ 2 ≤ ∑ x, T y x * (4 * H ^ 2) := by
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hT.1 y x)
    have h1 := hH x; have h2 := hTH y
    have : |h x - (T *ᵥ h) y| ≤ 2 * H := (abs_sub _ _).trans (by linarith)
    nlinarith [abs_nonneg (h x - (T *ᵥ h) y), sq_abs (h x - (T *ᵥ h) y)]
  rw [← Finset.sum_mul, hT.2, one_mul] at this
  linarith

theorem mart_sq {μ : S → ℝ} {T : Matrix S S ℝ} (hμ : IsProbVec μ) (hT : IsStochastic T)
    (h : S → ℝ) (H : ℝ) (hH : ∀ x, |h x| ≤ H) (hTH : ∀ x, |(T *ᵥ h) x| ≤ H) (n : ℕ) :
    ∑ s, pw μ T n s * mart T h n s ^ 2 ≤ 4 * H ^ 2 * n := by
  induction n with
  | zero => simp [mart]
  | succ n ih =>
    rw [sum_split]
    simp_rw [pw_snoc, mart_snoc]
    have : ∀ s : Fin (n + 1) → S, ∑ x, pw μ T n s * T (s (Fin.last n)) x *
        (mart T h n s + (h x - (T *ᵥ h) (s (Fin.last n)))) ^ 2 ≤
        pw μ T n s * mart T h n s ^ 2 + pw μ T n s * (4 * H ^ 2) := by
      intro s
      simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_add]
      exact mul_le_mul_of_nonneg_left (inner_bound hT h H hH hTH _ _) (pw_nonneg hμ hT n s)
    refine (Finset.sum_le_sum fun s _ => this s).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, pw_sum hμ hT]
    push_cast; linarith

end IRRp

open InterferenceDecision IRRp in
theorem solution {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] (T : Matrix S S ℝ)
    (hT : IsStochastic T) (hirr : IsIrreducible T) (μ : S → ℝ) (hμ : IsProbVec μ) (f : S → ℝ) :
    IsStationaryDist T (stationaryDist T) ∧
      (∀ φ, IsStationaryDist T φ → φ = stationaryDist T) ∧
      ConvInProb (Ω := fun N => Fin N → S)
        (fun N s => (if h : 0 < N then μ (s ⟨0, h⟩) else 1) *
          ∏ i : Fin N, if h : (i : ℕ) + 1 < N then T (s i) (s ⟨i + 1, h⟩) else 1)
        (fun N s => (∑ i, f (s i)) / N) (∑ x, stationaryDist T x * f x) := by
  obtain ⟨φ0, hφ0⟩ := exists_stat hT
  have hEU : ∃! φ, IsStationaryDist T φ := ⟨φ0, hφ0, fun ψ hψ => stat_unique hT hirr hψ hφ0⟩
  have hstat : IsStationaryDist T (stationaryDist T) := by
    unfold stationaryDist; rw [dif_pos hEU]; exact hEU.exists.choose_spec
  refine ⟨hstat, fun φ hφ => stat_unique hT hirr hφ hstat, ?_⟩
  set φ := stationaryDist T
  set m := ∑ x, φ x * f x with hm
  set g : S → ℝ := fun x => f x - m with hgdef
  have hg0 : ∑ x, φ x * g x = 0 := by
    simp only [hgdef, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hstat.2.1, one_mul]
    rw [← hm]; ring
  obtain ⟨h, hh⟩ := poisson hT hirr hstat g hg0
  set H := ∑ x, |h x| with hHdef
  have hH : ∀ x, |h x| ≤ H := fun x =>
    Finset.single_le_sum (f := fun x => |h x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  have hTH : ∀ x, |(T *ᵥ h) x| ≤ H := by
    intro x
    calc |(T *ᵥ h) x| = |∑ y, T x y * h y| := rfl
      _ ≤ ∑ y, |T x y * h y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y, T x y * H := Finset.sum_le_sum fun y _ => by
          rw [abs_mul, abs_of_nonneg (hT.1 x y)]
          exact mul_le_mul_of_nonneg_left (hH y) (hT.1 x y)
      _ = H := by rw [← Finset.sum_mul, hT.2, one_mul]
  have H0 : 0 ≤ H := Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- second moment bound
  have hG : ∀ n : ℕ, ∑ s, pw μ T n s * (∑ i, g (s i)) ^ 2 ≤ 8 * H ^ 2 * (n + 1) := by
    intro n
    have hpt : ∀ s : Fin (n + 1) → S, pw μ T n s * (∑ i, g (s i)) ^ 2 ≤
        pw μ T n s * (8 * H ^ 2) + 2 * (pw μ T n s * mart T h n s ^ 2) := by
      intro s
      rw [sum_decomp T h g hh n s]
      have hB : |h (s 0) - (T *ᵥ h) (s (Fin.last n))| ≤ 2 * H :=
        (abs_sub _ _).trans (by linarith [hH (s 0), hTH (s (Fin.last n))])
      have hB2 : (h (s 0) - (T *ᵥ h) (s (Fin.last n))) ^ 2 ≤ 4 * H ^ 2 := by
        nlinarith [abs_nonneg (h (s 0) - (T *ᵥ h) (s (Fin.last n))),
          sq_abs (h (s 0) - (T *ᵥ h) (s (Fin.last n)))]
      have hp := pw_nonneg hμ hT n s
      have : (h (s 0) - (T *ᵥ h) (s (Fin.last n)) + mart T h n s) ^ 2 ≤
          8 * H ^ 2 + 2 * mart T h n s ^ 2 := by
        nlinarith [sq_nonneg (h (s 0) - (T *ᵥ h) (s (Fin.last n)) - mart T h n s)]
      nlinarith
    refine (Finset.sum_le_sum fun s _ => hpt s).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, pw_sum hμ hT, ← Finset.mul_sum]
    have := mart_sq hμ hT h H hH hTH n
    nlinarith
  intro ε hε
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hbound : ∀ n : ℕ, probOf (fun s : Fin (n + 1) → S =>
      (if h : 0 < n + 1 then μ (s ⟨0, h⟩) else 1) *
        ∏ i : Fin (n + 1), if h : (i : ℕ) + 1 < n + 1 then T (s i) (s ⟨i + 1, h⟩) else 1)
      (fun s => ε < |(∑ i, f (s i)) / ((n + 1 : ℕ) : ℝ) - m|) ≤ 8 * H ^ 2 / ε ^ 2 / ((n : ℝ) + 1) := by
    intro n
    unfold probOf
    simp_rw [weight_eq]
    have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpt : ∀ s : Fin (n + 1) → S,
        (if ε < |(∑ i, f (s i)) / ((n + 1 : ℕ) : ℝ) - m| then pw μ T n s else 0) ≤
          pw μ T n s * (∑ i, g (s i)) ^ 2 / (ε ^ 2 * ((n : ℝ) + 1) ^ 2) := by
      intro s
      have hp := pw_nonneg hμ hT n s
      split_ifs with hE
      · have hsum : (∑ i, f (s i)) / ((n + 1 : ℕ) : ℝ) - m = (∑ i, g (s i)) / ((n : ℝ) + 1) := by
          simp only [hgdef, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; field_simp
        rw [hsum, abs_div, abs_of_pos hN, lt_div_iff₀ hN] at hE
        rw [le_div_iff₀ (by positivity)]
        have h1 : (ε * ((n : ℝ) + 1)) ^ 2 < (∑ i, g (s i)) ^ 2 := by
          have := abs_nonneg (∑ i, g (s i))
          nlinarith [sq_abs (∑ i, g (s i)), mul_pos hε hN]
        nlinarith
      · positivity
    refine (Finset.sum_le_sum fun s _ => hpt s).trans ?_
    rw [← Finset.sum_div]
    rw [div_le_iff₀ (by positivity)]
    have := hG n
    have e : 8 * H ^ 2 / ε ^ 2 / ((n : ℝ) + 1) * (ε ^ 2 * ((n : ℝ) + 1) ^ 2) =
        8 * H ^ 2 * ((n : ℝ) + 1) := by field_simp
    rw [e]; exact this
  have hlim : Tendsto (fun n : ℕ => 8 * H ^ 2 / ε ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (8 * H ^ 2 / ε ^ 2)
    rw [mul_zero] at this
    exact this.congr (fun n => by ring)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => ?_)
    (fun n => hbound n)
  unfold probOf
  refine Finset.sum_nonneg fun s _ => ?_
  split_ifs
  · beta_reduce; rw [weight_eq]; exact pw_nonneg hμ hT n s
  · exact le_rfl
