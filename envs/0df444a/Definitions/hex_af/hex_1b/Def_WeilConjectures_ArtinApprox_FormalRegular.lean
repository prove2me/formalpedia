-- Prove2me | Definitions.hex_af.hex_1b.Def_WeilConjectures_ArtinApprox_FormalRegular
-- name    : WeilConjectures_ArtinApprox_FormalRegular
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T17:51:07.404759+00:00
-- url     : https://prove2.me/theorems/af1b792b-cd21-4340-8bbd-20c67a9a3023
-- title:
--   Power series regular in one variable and the shear automorphisms making a nonzero series regular
-- statement:
--   Let $R$ be a commutative ring and $R[[x_0,\dots,x_n]]$.
--   - `axisRestrict`: $g\mapsto g(x_0,0,\dots,0)\in R[[x_0]]$; `IsXRegular g d`: this restriction has order exactly $d$ ($g$ is $x_0$-regular of order $d$), a property stable modulo $(x)^{d+1}$.
--   - `shiftHom e s` (for exponents $e_k\ne0$): the substitution $x_0\mapsto x_0$, $x_{k+1}\mapsto x_{k+1}+s\,x_0^{e_k}$; `shiftEquiv e` is the automorphism for $s=1$, with inverse $s=-1$. It preserves $(x)^c$, the order, the constant coefficient; its polynomial counterpart (`shiftVecPoly`) transforms polynomial systems (`shiftSys`) compatibly with substitution.
--   - Combinatorial bounds (colexicographic minimum, geometric weights) show that for suitable $e$ the image of a nonzero series under `shiftEquiv e` is $x_0$-regular (over a field).
--   - Henselian local rings are preserved by ring isomorphisms; images of the variables under the shear stay in the maximal ideal.
--
--   These are the preliminaries of the Weierstrass preparation step in the proof of Artin approximation.
-- source:
--   Auxiliary statement of this formalization (standard commutative algebra (power series), no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Definitions.hex_47.hex_13.Def_WeilConjectures_ArtinApprox_FormalOrder

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Power series regular in one variable and the shear automorphisms making a nonzero series regular -/

noncomputable section

namespace WeilConjectures.ArtinApprox.Formal

open MvPowerSeries

universe u v

section Axis

variable (R : Type v) [CommRing R] (n : ℕ)

/-- The restriction `g ↦ g(x₀, 0, …, 0)` to the first axis. -/
def axisRestrict : MvPowerSeries (Fin (n + 1)) R →+* PowerSeries R :=
  (PowerSeries.map (constantCoeff (σ := Fin n) (R := R))).comp (finSuccEquiv R n).toRingHom

variable {R n}

theorem coeff_axisRestrict (g : MvPowerSeries (Fin (n + 1)) R) (k : ℕ) :
    PowerSeries.coeff k (axisRestrict R n g) = coeff (Finsupp.single 0 k) g := by
  simp only [axisRestrict, RingHom.coe_comp, Function.comp_apply, PowerSeries.coeff_map]
  rw [← coeff_zero_eq_constantCoeff_apply]
  change coeff 0 (PowerSeries.coeff k (finSuccEquiv R n g)) = _
  rw [coeff_coeff_finSuccEquiv, Finsupp.cons_zero_eq_single_zero]

@[simp]
theorem axisRestrict_X_zero : axisRestrict R n (X 0) = PowerSeries.X := by
  simp [axisRestrict]

@[simp]
theorem axisRestrict_X_succ (k : Fin n) : axisRestrict R n (X k.succ) = 0 := by
  simp [axisRestrict]

@[simp]
theorem axisRestrict_C (r : R) : axisRestrict R n (C r) = PowerSeries.C r := by
  simp [axisRestrict]

/-- `g` is `x₀`-regular of order `d`: its restriction to the first axis has order `d`. -/
def IsXRegular (g : MvPowerSeries (Fin (n + 1)) R) (d : ℕ) : Prop :=
  (axisRestrict R n g).order = d

theorem isXRegular_iff {g : MvPowerSeries (Fin (n + 1)) R} {d : ℕ} :
    IsXRegular g d ↔ coeff (Finsupp.single 0 d) g ≠ 0 ∧
      ∀ k < d, coeff (Finsupp.single 0 k) g = 0 := by
  rw [IsXRegular, PowerSeries.order_eq]
  simp only [Nat.cast_inj, Nat.cast_lt, coeff_axisRestrict]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1 d rfl, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun i hi ↦ hi ▸ h1, h2⟩

theorem IsXRegular.of_sub_mem_spanX_pow {g g' : MvPowerSeries (Fin (n + 1)) R} {d c : ℕ}
    (h : IsXRegular g' d) (hc : g - g' ∈ spanX (Fin (n + 1)) R ^ c) (hdc : d < c) :
    IsXRegular g d := by
  have key : ∀ k ≤ d, coeff (Finsupp.single 0 k) g = coeff (Finsupp.single 0 k) g' := by
    intro k hk
    have := coeff_eq_zero_of_mem_spanX_pow hc (d := Finsupp.single 0 k)
      (by rw [Finsupp.degree_single]; omega)
    rwa [map_sub, sub_eq_zero] at this
  rw [isXRegular_iff] at h ⊢
  exact ⟨by rw [key d le_rfl]; exact h.1, fun k hk ↦ by rw [key k hk.le]; exact h.2 k hk⟩

end Axis

section Shift

variable {R : Type v} [CommRing R] {n : ℕ}

/-- The substitution vector `x₀ ↦ x₀`, `x_{k+1} ↦ x_{k+1} + s x₀^{e k}`. -/
def shiftVec (e : Fin n → ℕ) (s : R) : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) R :=
  Fin.cons (X 0) fun k ↦ X k.succ + C s * X 0 ^ e k

@[simp] theorem shiftVec_zero (e : Fin n → ℕ) (s : R) : shiftVec e s 0 = X 0 := rfl

@[simp] theorem shiftVec_succ (e : Fin n → ℕ) (s : R) (k : Fin n) :
    shiftVec e s k.succ = X k.succ + C s * X 0 ^ e k := rfl

theorem constantCoeff_shiftVec {e : Fin n → ℕ} (he : ∀ k, e k ≠ 0) (s : R) (i : Fin (n + 1)) :
    constantCoeff (shiftVec e s i) = 0 := by
  cases i using Fin.cases with
  | zero => simp
  | succ k => simp [zero_pow (he k)]

theorem hasSubst_shiftVec {e : Fin n → ℕ} (he : ∀ k, e k ≠ 0) (s : R) :
    HasSubst (shiftVec e s) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_shiftVec he s)

/-- The shear substitution `x_{k+1} ↦ x_{k+1} + s x₀^{e k}` of power series. -/
def shiftHom (e : Fin n → ℕ) (s : R) (he : ∀ k, e k ≠ 0) :
    MvPowerSeries (Fin (n + 1)) R →ₐ[R] MvPowerSeries (Fin (n + 1)) R :=
  substAlgHom (hasSubst_shiftVec he s)

theorem shiftHom_apply {e : Fin n → ℕ} (s : R) (he : ∀ k, e k ≠ 0)
    (f : MvPowerSeries (Fin (n + 1)) R) : shiftHom e s he f = subst (shiftVec e s) f := by
  rw [shiftHom, coe_substAlgHom]

@[simp]
theorem shiftHom_X {e : Fin n → ℕ} (s : R) (he : ∀ k, e k ≠ 0) (i : Fin (n + 1)) :
    shiftHom e s he (X i) = shiftVec e s i := by
  rw [shiftHom_apply, subst_X (hasSubst_shiftVec he s)]

theorem shiftHom_shiftHom {e : Fin n → ℕ} (s t : R) (he : ∀ k, e k ≠ 0)
    (f : MvPowerSeries (Fin (n + 1)) R) :
    shiftHom e t he (shiftHom e s he f) = shiftHom e (s + t) he f := by
  simp only [shiftHom_apply]
  rw [subst_comp_subst_apply (hasSubst_shiftVec he s) (hasSubst_shiftVec he t)]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => simp [subst_X (hasSubst_shiftVec he t)]
  | succ k =>
    have ht := hasSubst_shiftVec he t
    simp only [shiftVec_succ]
    rw [subst_add ht, subst_mul ht, subst_pow ht, subst_X ht, subst_X ht, subst_C]
    simp only [shiftVec_succ, shiftVec_zero, map_add]
    ring

theorem shiftHom_zero {e : Fin n → ℕ} (he : ∀ k, e k ≠ 0) (f : MvPowerSeries (Fin (n + 1)) R) :
    shiftHom e 0 he f = f := by
  rw [shiftHom_apply]
  have : shiftVec e (0 : R) = X := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ k => simp
  rw [this, subst_self, id]

/-- The shear automorphism `x_{k+1} ↦ x_{k+1} + x₀^{e k}`, with inverse the shear by `-1`. -/
def shiftEquiv (e : Fin n → ℕ) (he : ∀ k, e k ≠ 0) :
    MvPowerSeries (Fin (n + 1)) R ≃ₐ[R] MvPowerSeries (Fin (n + 1)) R :=
  AlgEquiv.ofAlgHom (shiftHom e 1 he) (shiftHom e (-1) he)
    (AlgHom.ext fun f ↦ by
      rw [AlgHom.comp_apply, shiftHom_shiftHom, neg_add_cancel, shiftHom_zero]; rfl)
    (AlgHom.ext fun f ↦ by
      rw [AlgHom.comp_apply, shiftHom_shiftHom, add_neg_cancel, shiftHom_zero]; rfl)

theorem shiftEquiv_apply {e : Fin n → ℕ} (he : ∀ k, e k ≠ 0) (f : MvPowerSeries (Fin (n + 1)) R) :
    shiftEquiv e he f = shiftHom e 1 he f := rfl

theorem shiftEquiv_symm_apply {e : Fin n → ℕ} (he : ∀ k, e k ≠ 0)
    (f : MvPowerSeries (Fin (n + 1)) R) : (shiftEquiv e he).symm f = shiftHom e (-1) he f := rfl

@[simp]
theorem shiftEquiv_X_zero {e : Fin n → ℕ} (he : ∀ k, e k ≠ 0) :
    shiftEquiv e he (X 0 : MvPowerSeries (Fin (n + 1)) R) = X 0 := by
  rw [shiftEquiv_apply, shiftHom_X, shiftVec_zero]

@[simp]
theorem shiftEquiv_X_succ {e : Fin n → ℕ} (he : ∀ k, e k ≠ 0) (k : Fin n) :
    shiftEquiv e he (X k.succ : MvPowerSeries (Fin (n + 1)) R) = X k.succ + X 0 ^ e k := by
  rw [shiftEquiv_apply, shiftHom_X, shiftVec_succ, map_one, one_mul]

@[simp]
theorem shiftEquiv_symm_X_succ {e : Fin n → ℕ} (he : ∀ k, e k ≠ 0) (k : Fin n) :
    (shiftEquiv e he).symm (X k.succ : MvPowerSeries (Fin (n + 1)) R) = X k.succ - X 0 ^ e k := by
  rw [shiftEquiv_symm_apply, shiftHom_X, shiftVec_succ, map_neg, map_one, neg_one_mul,
    sub_eq_add_neg]

theorem le_order_shiftHom {e : Fin n → ℕ} (s : R) (he : ∀ k, e k ≠ 0)
    (f : MvPowerSeries (Fin (n + 1)) R) : f.order ≤ (shiftHom e s he f).order := by
  rw [shiftHom_apply]
  refine le_trans ?_ (le_order_subst (hasSubst_shiftVec he s) f)
  have h1 : (1 : ℕ∞) ≤ ⨅ i, (shiftVec e s i).order :=
    le_iInf fun i ↦ (one_le_order_iff_constCoeff_eq_zero).2 (constantCoeff_shiftVec he s i)
  calc f.order = 1 * f.order := (one_mul _).symm
    _ ≤ (⨅ i, (shiftVec e s i).order) * f.order := mul_le_mul_left h1 _

theorem order_shiftHom {e : Fin n → ℕ} (s : R) (he : ∀ k, e k ≠ 0)
    (f : MvPowerSeries (Fin (n + 1)) R) : (shiftHom e s he f).order = f.order := by
  refine le_antisymm ?_ (le_order_shiftHom s he f)
  calc (shiftHom e s he f).order ≤ (shiftHom e (-s) he (shiftHom e s he f)).order :=
        le_order_shiftHom _ he _
    _ = f.order := by rw [shiftHom_shiftHom, add_neg_cancel, shiftHom_zero]

theorem shiftHom_mem_spanX_pow_iff {e : Fin n → ℕ} (s : R) (he : ∀ k, e k ≠ 0)
    {f : MvPowerSeries (Fin (n + 1)) R} {c : ℕ} :
    shiftHom e s he f ∈ spanX (Fin (n + 1)) R ^ c ↔ f ∈ spanX (Fin (n + 1)) R ^ c := by
  rw [mem_spanX_pow_iff_le_order, mem_spanX_pow_iff_le_order, order_shiftHom]

theorem shiftEquiv_mem_spanX_pow_iff {e : Fin n → ℕ} (he : ∀ k, e k ≠ 0)
    {f : MvPowerSeries (Fin (n + 1)) R} {c : ℕ} :
    shiftEquiv e he f ∈ spanX (Fin (n + 1)) R ^ c ↔ f ∈ spanX (Fin (n + 1)) R ^ c :=
  shiftHom_mem_spanX_pow_iff 1 he

@[simp]
theorem shiftHom_C {e : Fin n → ℕ} (s : R) (he : ∀ k, e k ≠ 0) (r : R) :
    shiftHom e s he (C r : MvPowerSeries (Fin (n + 1)) R) = C r := by
  rw [shiftHom_apply, subst_C]

theorem constantCoeff_shiftHom {e : Fin n → ℕ} (s : R) (he : ∀ k, e k ≠ 0)
    (f : MvPowerSeries (Fin (n + 1)) R) : constantCoeff (shiftHom e s he f) = constantCoeff f := by
  have h0 : constantCoeff (f - C (constantCoeff f)) = 0 := by simp
  have h1 : constantCoeff (shiftHom e s he (f - C (constantCoeff f))) = 0 := by
    rw [← one_le_order_iff_constCoeff_eq_zero, order_shiftHom] at *
    exact h0
  rw [map_sub, shiftHom_C, map_sub, constantCoeff_C, sub_eq_zero] at h1
  exact h1

/-- The polynomial shear substitution vector. -/
def shiftVecPoly (e : Fin n → ℕ) (s : R) : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R :=
  Fin.cons (MvPolynomial.X 0) fun k ↦
    MvPolynomial.X k.succ + MvPolynomial.C s * MvPolynomial.X 0 ^ e k

@[simp] theorem shiftVecPoly_zero (e : Fin n → ℕ) (s : R) :
    shiftVecPoly e s 0 = MvPolynomial.X 0 := rfl

@[simp] theorem shiftVecPoly_succ (e : Fin n → ℕ) (s : R) (k : Fin n) :
    shiftVecPoly e s k.succ = MvPolynomial.X k.succ + MvPolynomial.C s * MvPolynomial.X 0 ^ e k :=
  rfl

theorem aeval_X_eq_coe {σ : Type*} (p : MvPolynomial σ R) :
    MvPolynomial.aeval (X : σ → MvPowerSeries σ R) p = (p : MvPowerSeries σ R) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem coe_shiftVecPoly (e : Fin n → ℕ) (s : R) :
    (fun i ↦ ((shiftVecPoly e s i : MvPolynomial (Fin (n + 1)) R) :
      MvPowerSeries (Fin (n + 1)) R)) =
      shiftVec e s := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ k => simp

variable {m : ℕ}

/-- A polynomial in `(x, y)` with the shear applied to the variables `x`. -/
def shiftSys (e : Fin n → ℕ) (s : R) (f : MvPolynomial (Fin (n + 1) ⊕ Fin m) R) :
    MvPolynomial (Fin (n + 1) ⊕ Fin m) R :=
  MvPolynomial.aeval (Sum.elim (fun i ↦ MvPolynomial.rename Sum.inl (shiftVecPoly e s i))
    (fun j ↦ MvPolynomial.X (Sum.inr j))) f

theorem shiftHom_aeval_sumElim {e : Fin n → ℕ} (s : R) (he : ∀ k, e k ≠ 0)
    (f : MvPolynomial (Fin (n + 1) ⊕ Fin m) R) (ŷ : Fin m → MvPowerSeries (Fin (n + 1)) R) :
    shiftHom e s he (MvPolynomial.aeval (Sum.elim X ŷ) f) =
      MvPolynomial.aeval (Sum.elim X fun j ↦ shiftHom e s he (ŷ j)) (shiftSys e s f) := by
  rw [MvPolynomial.comp_aeval_apply, shiftSys, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun V ↦ MvPolynomial.aeval V f) ?_
  funext v
  cases v with
  | inl i =>
    simp only [Sum.elim_inl, shiftHom_X, MvPolynomial.aeval_rename]
    rw [show (Sum.elim X fun j ↦ shiftHom e s he (ŷ j)) ∘ Sum.inl =
      (X : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) R) from rfl, aeval_X_eq_coe,
      ← coe_shiftVecPoly e s]
  | inr j => simp

theorem shiftEquiv_aeval_sumElim {e : Fin n → ℕ} (he : ∀ k, e k ≠ 0)
    (f : MvPolynomial (Fin (n + 1) ⊕ Fin m) R) (ŷ : Fin m → MvPowerSeries (Fin (n + 1)) R) :
    shiftEquiv e he (MvPolynomial.aeval (Sum.elim X ŷ) f) =
      MvPolynomial.aeval (Sum.elim X fun j ↦ shiftEquiv e he (ŷ j)) (shiftSys e 1 f) :=
  shiftHom_aeval_sumElim 1 he f ŷ

end Shift

section Regularize

theorem sum_fin_split {N : ℕ} (f : Fin N → ℕ) (j : Fin N) :
    ∑ i, f i = ∑ i ∈ Finset.univ.filter (· < j), f i + f j +
      ∑ i ∈ Finset.univ.filter (j < ·), f i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < j), add_assoc]
  congr 1
  have : Finset.univ.filter (fun i ↦ ¬ i < j) = insert j (Finset.univ.filter (j < ·)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_lt]
    constructor
    · intro h; rcases h.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact h.ge
      · exact h.le
  rw [this, Finset.sum_insert (by simp)]

theorem geom_bound (M : ℕ) (j : ℕ) : ∑ t ∈ Finset.range j, M ^ t * (M - 1) + 1 ≤ M ^ j ∨ M = 0 := by
  rcases Nat.eq_zero_or_pos M with h | h
  · exact Or.inr h
  left
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : M ^ j * (M - 1) + M ^ j = M ^ j * M := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h]
    calc ∑ x ∈ Finset.range j, M ^ x * (M - 1) + M ^ j * (M - 1) + 1
        = (∑ x ∈ Finset.range j, M ^ x * (M - 1) + 1) + M ^ j * (M - 1) := by ring
      _ ≤ M ^ j + M ^ j * (M - 1) := by omega
      _ = M ^ j * M := by rw [add_comm, this]

theorem sum_lt_pow_of_lt {N M : ℕ} (a : Fin N → ℕ) (ha : ∀ i, a i < M) (j : Fin N) :
    ∑ i ∈ Finset.univ.filter (· < j), M ^ (i : ℕ) * a i < M ^ (j : ℕ) := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (ha j)
  have h1 : ∑ i ∈ Finset.univ.filter (· < j), M ^ (i : ℕ) * a i ≤
      ∑ i ∈ Finset.univ.filter (· < j), M ^ (i : ℕ) * (M - 1) :=
    Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (by have := ha i; omega)
  have h2 : ∑ i ∈ Finset.univ.filter (· < j), M ^ (i : ℕ) * (M - 1) ≤
      ∑ t ∈ Finset.range j, M ^ t * (M - 1) := by
    have hmap := Finset.sum_map (Finset.univ.filter (· < j)) Fin.valEmbedding
      (fun t ↦ M ^ t * (M - 1))
    simp only [Fin.valEmbedding_apply] at hmap
    rw [← hmap]
    refine Finset.sum_le_sum_of_subset fun t ht ↦ ?_
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    exact Finset.mem_range.2 hi
  rcases geom_bound M j with h3 | h3
  · omega
  · omega

theorem weight_lt_of_colex {N M : ℕ} (a b : Fin N → ℕ) (ha : ∀ i, a i < M) (j : Fin N)
    (hj : a j < b j) (hgt : ∀ i, j < i → a i = b i) :
    ∑ i : Fin N, M ^ (i : ℕ) * a i < ∑ i : Fin N, M ^ (i : ℕ) * b i := by
  rw [sum_fin_split _ j, sum_fin_split (fun i : Fin N ↦ M ^ (i : ℕ) * b i) j]
  have h3 : ∑ i ∈ Finset.univ.filter (j < ·), M ^ (i : ℕ) * a i =
      ∑ i ∈ Finset.univ.filter (j < ·), M ^ (i : ℕ) * b i :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [hgt i (Finset.mem_filter.1 hi).2]
  rw [h3]
  have h1 := sum_lt_pow_of_lt a ha j
  have h2 : M ^ (j : ℕ) * a j + M ^ (j : ℕ) ≤ M ^ (j : ℕ) * b j := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  have h0 := Nat.zero_le (∑ i ∈ Finset.univ.filter (· < j), M ^ (i : ℕ) * b i)
  omega

variable {R : Type v} [CommRing R] {n : ℕ}

theorem axisRestrict_prod_shiftVec (e : Fin n → ℕ) (d : Fin (n + 1) →₀ ℕ) :
    axisRestrict R n (d.prod fun s k ↦ shiftVec e 1 s ^ k) =
      PowerSeries.X ^ Finsupp.weight (Fin.cons 1 e : Fin (n + 1) → ℕ) d := by
  rw [map_finsuppProd]
  have hs : ∀ s : Fin (n + 1), axisRestrict R n (shiftVec e 1 s) =
      PowerSeries.X ^ (Fin.cons 1 e : Fin (n + 1) → ℕ) s := by
    intro s
    cases s using Fin.cases with
    | zero => simp
    | succ k => simp
  simp only [map_pow, hs, ← pow_mul]
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

theorem coeff_axisRestrict_shiftEquiv {e : Fin n → ℕ} (he : ∀ k, e k ≠ 0)
    (g : MvPowerSeries (Fin (n + 1)) R) (N : ℕ) :
    PowerSeries.coeff N (axisRestrict R n (shiftEquiv e he g)) =
      ∑ᶠ d, coeff d g •
        (if N = Finsupp.weight (Fin.cons 1 e : Fin (n + 1) → ℕ) d then 1 else 0) := by
  rw [coeff_axisRestrict, shiftEquiv_apply, shiftHom_apply, coeff_subst (hasSubst_shiftVec he 1)]
  congr 1
  funext d
  rw [← coeff_axisRestrict, axisRestrict_prod_shiftVec, PowerSeries.coeff_X_pow]

theorem exists_colexMin {g : MvPowerSeries (Fin (n + 1)) R} (hg : g ≠ 0) :
    ∃ α : Fin (n + 1) →₀ ℕ, coeff α g ≠ 0 ∧ ∀ d : Fin (n + 1) →₀ ℕ, coeff d g ≠ 0 →
      ¬ ∃ j, (∀ i, j < i → d i = α i) ∧ d j < α j := by
  have wf : WellFounded (InvImage (Pi.Lex (· > ·) (fun {_ : Fin (n + 1)} (a b : ℕ) ↦ a < b))
      (fun d : Fin (n + 1) →₀ ℕ ↦ (d : Fin (n + 1) → ℕ))) :=
    InvImage.wf _ (Pi.Lex.wellFounded _ fun _ ↦ wellFounded_lt)
  have hS : {d : Fin (n + 1) →₀ ℕ | coeff d g ≠ 0}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hg (MvPowerSeries.ext fun d ↦ by
      by_contra hd
      have : d ∈ ({d : Fin (n + 1) →₀ ℕ | coeff d g ≠ 0} : Set _) := hd
      rw [h] at this
      exact this)
  refine ⟨wf.min _ hS, wf.min_mem _ hS,
    fun d hd hlt ↦ wf.not_lt_min {d | coeff d g ≠ 0} (x := d) hd ?_⟩
  obtain ⟨j, hj1, hj2⟩ := hlt
  exact ⟨j, fun i hi ↦ hj1 i hi, hj2⟩

end Regularize

section Henselian

theorem henselianLocalRing_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    [HenselianLocalRing A] (φ : A ≃+* B) : HenselianLocalRing B := by
  have : Nontrivial B := φ.injective.nontrivial
  have : IsLocalRing B := IsLocalRing.of_surjective' φ.toRingHom φ.surjective
  have hmem : ∀ a : A, φ a ∈ IsLocalRing.maximalIdeal B ↔ a ∈ IsLocalRing.maximalIdeal A := by
    intro a
    simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [show φ a = φ.toMulEquiv a from rfl, isUnit_map_iff φ.toMulEquiv]
  have heval : ∀ (p : Polynomial B) (b : B),
      (p.map φ.symm.toRingHom).eval (φ.symm b) = φ.symm (p.eval b) := by
    intro p b
    rw [Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply φ.symm.toRingHom b
  refine ⟨fun f hf b₀ hb₀ hd ↦ ?_⟩
  obtain ⟨a, ha, hab⟩ := HenselianLocalRing.is_henselian (f.map φ.symm.toRingHom) (hf.map _)
    (φ.symm b₀)
    (by rw [heval, ← hmem, RingEquiv.apply_symm_apply]; exact hb₀)
    (by
      rw [Polynomial.derivative_map, heval]
      exact (isUnit_map_iff φ.symm.toMulEquiv _).2 hd)
  refine ⟨φ a, ?_, ?_⟩
  · have h1 := heval f (φ a)
    rw [RingEquiv.symm_apply_apply] at h1
    have : f.eval (φ a) = φ ((f.map φ.symm.toRingHom).eval a) := by
      rw [h1, RingEquiv.apply_symm_apply]
    rw [Polynomial.IsRoot, this, ha.eq_zero, map_zero]
  · rw [show φ a - b₀ = φ (a - φ.symm b₀) by simp, hmem]; exact hab

variable {K : Type u} [Field K] {n : ℕ}

theorem shiftEquiv_map_X_mem {e : Fin n → ℕ} (he : ∀ k, e k ≠ 0)
    {R' : Subalgebra K (MvPowerSeries (Fin (n + 1)) K)}
    (hX : ∀ i, (X i : MvPowerSeries (Fin (n + 1)) K) ∈ R') (i : Fin (n + 1)) :
    (X i : MvPowerSeries (Fin (n + 1)) K) ∈ R'.map (shiftEquiv e he).toAlgHom := by
  refine ⟨(shiftEquiv e he).symm (X i), ?_, by simp⟩
  cases i using Fin.cases with
  | zero =>
    rw [show (shiftEquiv e he).symm (X 0) = X 0 by
      rw [AlgEquiv.symm_apply_eq, shiftEquiv_X_zero]]
    exact hX 0
  | succ k =>
    rw [shiftEquiv_symm_X_succ]
    exact R'.sub_mem (hX _) (R'.pow_mem (hX 0) _)

theorem henselianLocalRing_map {e : Fin n → ℕ} (he : ∀ k, e k ≠ 0)
    (R' : Subalgebra K (MvPowerSeries (Fin (n + 1)) K)) [HenselianLocalRing R'] :
    HenselianLocalRing (R'.map (shiftEquiv e he).toAlgHom) :=
  henselianLocalRing_of_ringEquiv
    (Subalgebra.equivMapOfInjective R' (shiftEquiv e he).toAlgHom
      (shiftEquiv e he).injective).toRingEquiv

theorem mem_maximalIdeal_map_iff {e : Fin n → ℕ} (he : ∀ k, e k ≠ 0)
    (R' : Subalgebra K (MvPowerSeries (Fin (n + 1)) K)) [hR : HenselianLocalRing R']
    (hmax : ∀ x : R', x ∈ @IsLocalRing.maximalIdeal R' _ hR.toIsLocalRing ↔
      constantCoeff (x : MvPowerSeries (Fin (n + 1)) K) = 0)
    (x : R'.map (shiftEquiv e he).toAlgHom) :
    x ∈ @IsLocalRing.maximalIdeal _ _ (henselianLocalRing_map he R').toIsLocalRing ↔
      constantCoeff (x : MvPowerSeries (Fin (n + 1)) K) = 0 := by
  have := henselianLocalRing_map he R'
  set φ := (Subalgebra.equivMapOfInjective R' (shiftEquiv e he).toAlgHom
    (shiftEquiv e he).injective)
  obtain ⟨y, rfl⟩ := φ.surjective x
  have hcoe : ((φ y : R'.map (shiftEquiv e he).toAlgHom) : MvPowerSeries (Fin (n + 1)) K) =
      shiftEquiv e he (y : MvPowerSeries (Fin (n + 1)) K) := rfl
  rw [hcoe, shiftEquiv_apply, constantCoeff_shiftHom, ← hmax y]
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rw [show φ y = φ.toMulEquiv y from rfl, isUnit_map_iff φ.toMulEquiv]

end Henselian

end WeilConjectures.ArtinApprox.Formal


