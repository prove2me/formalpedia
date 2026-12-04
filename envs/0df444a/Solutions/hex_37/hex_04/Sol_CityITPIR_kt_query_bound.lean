-- Prove2me | solution 1 for CityITPIR.kt_query_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T04:04:24.337171+00:00
-- url     : https://prove2.me/submissions/862cd968-058e-4003-9349-2f34a865e3cc

import Mathlib
import Definitions.hex_3c.hex_3b.Def_CityITPIR
import Theorems.hex_3a.hex_67.Thm_QAlgorithms_DeWolf_nayak_qrac_lower_bound


namespace CityITPIR

open Matrix Finset

/-- `k`-fold Kronecker power, indexed by `Fin k → ι`. -/
def kpow {ι : Type} (k : ℕ) (A : Matrix ι ι ℂ) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  fun a b => ∏ r, A (a r) (b r)

set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem kpow_mul (k : ℕ) (A B : Matrix ι ι ℂ) : kpow k A * kpow k B = kpow k (A * B) := by
  ext a b
  simp only [kpow, mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib]

theorem kpow_one (k : ℕ) : kpow k (1 : Matrix ι ι ℂ) = 1 := by
  ext a b
  simp only [kpow, one_apply]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

theorem kpow_conjTranspose (k : ℕ) (A : Matrix ι ι ℂ) : (kpow k A)ᴴ = kpow k Aᴴ := by
  ext a b
  simp [kpow, conjTranspose_apply, star_prod]

theorem kpow_diagonal (k : ℕ) (d : ι → ℂ) :
    kpow k (diagonal d) = diagonal fun a => ∏ r, d (a r) := by
  ext a b
  simp only [kpow, diagonal_apply]
  by_cases h : a = b
  · subst h; simp
  · have : ∃ r, a r ≠ b r := by
      by_contra hc; push Not at hc; exact h (funext hc)
    obtain ⟨r, hr⟩ := this
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)

theorem trace_kpow (k : ℕ) (A : Matrix ι ι ℂ) : (kpow k A).trace = A.trace ^ k := by
  simp only [trace, Matrix.diag, kpow]
  have := Fintype.prod_sum (fun (_ : Fin k) (j : ι) => A j j)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  rw [this]

end CityITPIR


namespace CityITPIR

open Finset

variable {J : Type} [Fintype J]

theorem sum_pi_succ (k : ℕ) (F : (Fin (k + 1) → J) → ℝ) :
    ∑ f, F f = ∑ j, ∑ f' : Fin k → J, F (Fin.cons j f') := by
  rw [← (Fin.consEquiv fun _ => J).sum_comp, Fintype.sum_prod_type]
  rfl

theorem iid_moments (p g : J → ℝ) (h1 : ∑ j, p j = 1) (h0 : ∑ j, p j * g j = 0) :
    ∀ k : ℕ, (∑ f : Fin k → J, ∏ r, p (f r)) = 1 ∧
      (∑ f : Fin k → J, (∏ r, p (f r)) * ∑ r, g (f r)) = 0 ∧
      (∑ f : Fin k → J, (∏ r, p (f r)) * (∑ r, g (f r)) ^ 2) = k * ∑ j, p j * g j ^ 2 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨A, B, C⟩ := ih
    simp only [sum_pi_succ, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [← Finset.mul_sum, A, mul_one, h1]
    · have : ∀ j, ∑ f' : Fin k → J, p j * (∏ r, p (f' r)) * (g j + ∑ r, g (f' r)) =
          p j * g j * (∑ f' : Fin k → J, ∏ r, p (f' r)) +
            p j * ∑ f' : Fin k → J, (∏ r, p (f' r)) * ∑ r, g (f' r) := by
        intro j
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f' _ => by ring
      simp_rw [this, A, B, mul_zero, add_zero, mul_one, h0]
    · have : ∀ j, ∑ f' : Fin k → J, p j * (∏ r, p (f' r)) * (g j + ∑ r, g (f' r)) ^ 2 =
          p j * g j ^ 2 * (∑ f' : Fin k → J, ∏ r, p (f' r)) +
            2 * (p j * g j) * (∑ f' : Fin k → J, (∏ r, p (f' r)) * ∑ r, g (f' r)) +
            p j * ∑ f' : Fin k → J, (∏ r, p (f' r)) * (∑ r, g (f' r)) ^ 2 := by
        intro j
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f' _ => by ring
      simp_rw [this, A, B, C, mul_zero, add_zero, mul_one]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, h1]
      push_cast
      ring

end CityITPIR


namespace CityITPIR

open Matrix QAlgorithms
open scoped ComplexOrder
set_option linter.unusedSectionVars false

/-- Embedding matrix `P : κ × β`, `P a b = [b = e a]`. -/
def embMat {κ β : Type} [DecidableEq β] (e : κ ↪ β) : Matrix κ β ℂ :=
  fun a b => if b = e a then 1 else 0

variable {κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β]

theorem embMat_mul_conj (e : κ ↪ β) : embMat e * (embMat e)ᴴ = 1 := by
  ext a a'
  simp only [embMat, mul_apply, conjTranspose_apply, one_apply]
  simp only [apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (e a)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem pad_trace (e : κ ↪ β) (A B : Matrix κ κ ℂ) :
    (((embMat e)ᴴ * A * embMat e) * ((embMat e)ᴴ * B * embMat e)).trace = (A * B).trace := by
  have h := embMat_mul_conj e
  calc (((embMat e)ᴴ * A * embMat e) * ((embMat e)ᴴ * B * embMat e)).trace
      = ((embMat e)ᴴ * (A * embMat e * (embMat e)ᴴ * B * embMat e)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((A * embMat e * (embMat e)ᴴ * B * embMat e) * (embMat e)ᴴ).trace :=
        trace_mul_comm _ _
    _ = (A * (embMat e * (embMat e)ᴴ) * B * (embMat e * (embMat e)ᴴ)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (A * B).trace := by rw [h, Matrix.mul_one, Matrix.mul_one]

theorem pad_psd (e : κ ↪ β) {A : Matrix κ κ ℂ} (hA : A.PosSemidef) :
    ((embMat e)ᴴ * A * embMat e).PosSemidef :=
  hA.conjTranspose_mul_mul_same _

theorem pad_density (e : κ ↪ β) {A : Matrix κ κ ℂ} (hA : IsDensityMatrix A) :
    IsDensityMatrix ((embMat e)ᴴ * A * embMat e) := by
  refine ⟨pad_psd e hA.1, ?_⟩
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, embMat_mul_conj, Matrix.mul_one,
    hA.2]

theorem pad_effect (e : κ ↪ β) {M : Matrix κ κ ℂ} (hM : IsEffect M) :
    IsEffect ((embMat e)ᴴ * M * embMat e) := by
  refine ⟨pad_psd e hM.1, ?_⟩
  set P := embMat e
  have hPP : P * Pᴴ = 1 := embMat_mul_conj e
  have key : (1 : Matrix β β ℂ) - Pᴴ * M * P =
      Pᴴ * (1 - M) * P + (1 - Pᴴ * P)ᴴ * (1 - Pᴴ * P) := by
    have h2 : (1 - Pᴴ * P)ᴴ * (1 - Pᴴ * P) = 1 - Pᴴ * P := by
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul]
      rw [show Pᴴ * P * (Pᴴ * P) = Pᴴ * (P * Pᴴ) * P by simp only [Matrix.mul_assoc], hPP,
        Matrix.mul_one]
      abel
    rw [h2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    abel
  rw [key]
  exact (pad_psd e hM.2).add (posSemidef_conjTranspose_mul_self _)

theorem nayak_general {n : ℕ} (ρ : (Fin n → Bool) → Matrix κ κ ℂ) (p : ℝ)
    (hp : 1 / 2 < p) (hp1 : p ≤ 1) (hρ : ∀ x, IsDensityMatrix (ρ x))
    (hM : ∀ i : Fin n, ∃ M : Matrix κ κ ℂ, IsEffect M ∧
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool,
        (if x i then effectProb M (ρ x) else 1 - effectProb M (ρ x)) ≥ p) :
    (1 - binEntropy2 p) * (n : ℝ) ≤ (Nat.clog 2 (Fintype.card κ) : ℝ) := by
  set m := Nat.clog 2 (Fintype.card κ)
  have hcard : Fintype.card κ ≤ Fintype.card (Qubits m) := by
    simp only [Qubits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_pow_clog (by norm_num) _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  set P := embMat e
  apply DeWolf.nayak_qrac_lower_bound (fun x => Pᴴ * ρ x * P) p hp hp1
  refine ⟨fun x => pad_density e (hρ x), fun i => ?_⟩
  obtain ⟨M, hMe, hMp⟩ := hM i
  refine ⟨Pᴴ * M * P, pad_effect e hMe, ?_⟩
  have : ∀ x, effectProb (Pᴴ * M * P) (Pᴴ * ρ x * P) = effectProb M (ρ x) := by
    intro x; simp only [effectProb]; rw [pad_trace]
  simp_rw [this]
  exact hMp

end CityITPIR


namespace CityITPIR

open Matrix
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Spectral data of a Hermitian matrix as plain matrices. -/
theorem spectral_data {O : Matrix ι ι ℂ} (hO : O.IsHermitian) :
    ∃ (W : Matrix ι ι ℂ) (lam : ι → ℝ), W * Wᴴ = 1 ∧ Wᴴ * W = 1 ∧
      O = W * diagonal (fun j => (lam j : ℂ)) * Wᴴ := by
  refine ⟨(hO.eigenvectorUnitary : Matrix ι ι ℂ), hO.eigenvalues, ?_, ?_, ?_⟩
  · have := (hO.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff] at this
    simpa [Matrix.star_eq_conjTranspose] using this
  · have := (hO.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff'] at this
    simpa [Matrix.star_eq_conjTranspose] using this
  · conv_lhs => rw [hO.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]

/-- Trace of `W D Wᴴ ρ` with diagonal `D`. -/
theorem trace_conj_diag (W ρ : Matrix ι ι ℂ) (d : ι → ℂ) :
    (W * diagonal d * Wᴴ * ρ).trace = ∑ j, d j * (Wᴴ * ρ * W) j j := by
  rw [show W * diagonal d * Wᴴ * ρ = W * (diagonal d * Wᴴ * ρ) by
    simp only [Matrix.mul_assoc], trace_mul_comm]
  rw [show diagonal d * Wᴴ * ρ * W = diagonal d * (Wᴴ * ρ * W) by
    simp only [Matrix.mul_assoc]]
  simp [trace, diagonal_mul]

theorem psd_diag_real {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (j : ι) :
    A j j = ((A j j).re : ℂ) ∧ 0 ≤ (A j j).re := by
  have h := hA.diag_nonneg (i := j)
  rw [Complex.nonneg_iff] at h
  refine ⟨Complex.ext (by simp) (by simp [h.2.symm]), h.1⟩

end CityITPIR


namespace CityITPIR

open Matrix QAlgorithms Finset
open scoped ComplexOrder

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem trace_diagonal_mul' {κ : Type} [Fintype κ] [DecidableEq κ] (d : κ → ℂ)
    (X : Matrix κ κ ℂ) : (diagonal d * X).trace = ∑ f, d f * X f f := by
  simp [trace, diagonal_mul]

theorem obs_effect {n : ℕ} (ρ : (Fin n → Bool) → Matrix ι ι ℂ)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (O : Matrix ι ι ℂ) (hO : O.IsHermitian) (V : ℝ)
    (i : Fin n) (hmean : ∀ x, ((O * ρ x).trace).re = if x i then -1 else 1)
    (hvar : ∀ x, ((O * O * ρ x).trace).re ≤ V) (k : ℕ) (hk : 0 < k) :
    ∃ M : Matrix (Fin k → ι) (Fin k → ι) ℂ, IsEffect M ∧
      ∀ x, (if x i then effectProb M (kpow k (ρ x))
        else 1 - effectProb M (kpow k (ρ x))) ≥ 1 - V / k := by
  obtain ⟨W, lam, hWW, hWW', hOeq⟩ := spectral_data hO
  set B := kpow k W with hB
  let good : (Fin k → ι) → Prop := fun f => ∑ r, lam (f r) < 0
  let ind : (Fin k → ι) → ℝ := fun f => if good f then 1 else 0
  set D : Matrix (Fin k → ι) (Fin k → ι) ℂ := diagonal fun f => ((ind f : ℝ) : ℂ) with hD
  have hBB : B * Bᴴ = 1 := by rw [hB, kpow_conjTranspose, kpow_mul, hWW, kpow_one]
  have hBB' : Bᴴ * B = 1 := by rw [hB, kpow_conjTranspose, kpow_mul, hWW', kpow_one]
  have hind01 : ∀ f, 0 ≤ ind f ∧ ind f ≤ 1 := by
    intro f; simp only [ind]; split_ifs <;> norm_num
  have hDpsd : D.PosSemidef := by
    rw [hD, posSemidef_diagonal_iff]
    intro f; exact_mod_cast (hind01 f).1
  have h1Dpsd : (1 - D).PosSemidef := by
    rw [hD, ← diagonal_one, diagonal_sub, posSemidef_diagonal_iff]
    intro f
    have := (hind01 f).2
    change (0 : ℂ) ≤ 1 - ((ind f : ℝ) : ℂ)
    rw [show (1 : ℂ) - ((ind f : ℝ) : ℂ) = (((1 - ind f) : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast (by linarith : (0 : ℝ) ≤ 1 - ind f)
  refine ⟨B * D * Bᴴ, ⟨hDpsd.mul_mul_conjTranspose_same B, ?_⟩, fun x => ?_⟩
  · have : (1 : Matrix (Fin k → ι) (Fin k → ι) ℂ) - B * D * Bᴴ = B * (1 - D) * Bᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hBB]
    rw [this]; exact h1Dpsd.mul_mul_conjTranspose_same B
  -- per-database analysis
  set σ := Wᴴ * ρ x * W with hσ
  have hσpsd : σ.PosSemidef := (hρ x).1.conjTranspose_mul_mul_same W
  set p : ι → ℝ := fun j => (σ j j).re with hp
  have hσp : ∀ j, σ j j = ((p j : ℝ) : ℂ) := fun j => (psd_diag_real hσpsd j).1
  have hp0 : ∀ j, 0 ≤ p j := fun j => (psd_diag_real hσpsd j).2
  have hsum1 : ∑ j, p j = 1 := by
    have htr : σ.trace = (ρ x).trace := by
      rw [hσ, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hWW, Matrix.mul_one]
    have : (σ.trace).re = 1 := by rw [htr, (hρ x).2]; simp
    rw [← this, trace, Complex.re_sum]; rfl
  have hmean' : ∑ j, p j * lam j = if x i then -1 else 1 := by
    rw [← hmean x, hOeq, trace_conj_diag, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hσ, hσp j, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  have hvar' : ∑ j, p j * lam j ^ 2 ≤ V := by
    have hOO : O * O = W * diagonal (fun j => ((lam j ^ 2 : ℝ) : ℂ)) * Wᴴ := by
      rw [hOeq]
      rw [show W * diagonal (fun j => (lam j : ℂ)) * Wᴴ * (W * diagonal (fun j => (lam j : ℂ)) * Wᴴ)
          = W * (diagonal (fun j => (lam j : ℂ)) * (Wᴴ * W) * diagonal (fun j => (lam j : ℂ))) * Wᴴ
          by simp only [Matrix.mul_assoc]]
      rw [hWW', Matrix.mul_one, diagonal_mul_diagonal]
      congr 3; funext j; push_cast; ring
    have := hvar x
    rw [hOO, trace_conj_diag, Complex.re_sum] at this
    convert this using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hσ, hσp j, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  -- the effect probability
  have heff : effectProb (B * D * Bᴴ) (kpow k (ρ x)) = ∑ f, ind f * ∏ r, p (f r) := by
    simp only [effectProb]
    rw [show B * D * Bᴴ * kpow k (ρ x) = B * (D * (Bᴴ * kpow k (ρ x))) by
      simp only [Matrix.mul_assoc], trace_mul_comm]
    rw [show D * (Bᴴ * kpow k (ρ x)) * B = D * (Bᴴ * kpow k (ρ x) * B) by
      simp only [Matrix.mul_assoc]]
    rw [hB, kpow_conjTranspose, kpow_mul, kpow_mul, ← hσ]
    rw [trace_diagonal_mul', Complex.re_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [kpow]
    rw [Finset.prod_congr rfl fun r _ => hσp (f r)]
    rw [← Complex.ofReal_prod, ← Complex.ofReal_mul, Complex.ofReal_re]
  -- Chebyshev
  set F : ℝ := if x i then -1 else 1 with hF
  have hF2 : F ^ 2 = 1 := by rw [hF]; split_ifs <;> norm_num
  set g : ι → ℝ := fun j => lam j - F with hg
  have hg0 : ∑ j, p j * g j = 0 := by
    simp only [hg, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, hmean', hF]
    ring
  have hg2 : ∑ j, p j * g j ^ 2 ≤ V - 1 := by
    have : ∑ j, p j * g j ^ 2 = ∑ j, p j * lam j ^ 2 - 2 * F * ∑ j, p j * lam j +
        F ^ 2 * ∑ j, p j := by
      simp only [hg, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, hsum1, hmean']
    have : F * F = 1 := by rw [← sq, hF2]
    nlinarith
  obtain ⟨hA, -, hC⟩ := iid_moments p g hsum1 hg0 k
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  -- bad indicator bounded by normalized square
  have hbad : ∀ f : Fin k → ι, (if x i then 1 - ind f else ind f) ≤
      (∑ r, g (f r)) ^ 2 / (k : ℝ) ^ 2 := by
    intro f
    have hsg : ∑ r, g (f r) = ∑ r, lam (f r) - k * F := by
      simp [hg, Finset.sum_sub_distrib]
    rw [le_div_iff₀ (by positivity)]
    by_cases hx : x i = true
    · simp only [hx, if_true] at hF ⊢
      simp only [ind, good]
      split_ifs with hgd
      · nlinarith [sq_nonneg (∑ r, g (f r))]
      · push Not at hgd
        rw [hsg, hF]
        nlinarith
    · simp only [hx, if_false, Bool.false_eq_true] at hF ⊢
      simp only [ind, good]
      split_ifs with hgd
      · rw [hsg, hF]
        nlinarith
      · nlinarith [sq_nonneg (∑ r, g (f r))]
  have hfail : (∑ f : Fin k → ι, (∏ r, p (f r)) * (if x i then 1 - ind f else ind f)) ≤ V / k := by
    calc (∑ f : Fin k → ι, (∏ r, p (f r)) * (if x i then 1 - ind f else ind f))
        ≤ ∑ f : Fin k → ι, (∏ r, p (f r)) * ((∑ r, g (f r)) ^ 2 / (k : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun f _ => ?_
          exact mul_le_mul_of_nonneg_left (hbad f) (Finset.prod_nonneg fun r _ => hp0 _)
      _ = (∑ f : Fin k → ι, (∏ r, p (f r)) * (∑ r, g (f r)) ^ 2) / (k : ℝ) ^ 2 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun f _ => by ring
      _ = k * (∑ j, p j * g j ^ 2) / (k : ℝ) ^ 2 := by rw [hC]
      _ ≤ k * (V - 1) / (k : ℝ) ^ 2 := by gcongr
      _ ≤ V / k := by
          rw [div_le_div_iff₀ (by positivity) hkpos]
          nlinarith
  rw [heff]
  by_cases hx : x i = true
  · simp only [hx, if_true] at hfail ⊢
    have : ∑ f : Fin k → ι, (∏ r, p (f r)) * (1 - ind f) =
        ∑ f : Fin k → ι, ∏ r, p (f r) - ∑ f : Fin k → ι, ind f * ∏ r, p (f r) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun f _ => by ring
    linarith
  · simp only [hx, if_false, Bool.false_eq_true] at hfail ⊢
    have : ∑ f : Fin k → ι, ind f * ∏ r, p (f r) =
        ∑ f : Fin k → ι, (∏ r, p (f r)) * ind f := by
      refine Finset.sum_congr rfl fun f _ => by ring
    rw [this]; linarith

theorem kpow_psd {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (k : ℕ) : (kpow k ρ).PosSemidef := by
  obtain ⟨W, lam, hWW, hWW', hρeq⟩ := spectral_data hρ.isHermitian
  have hdiag : (diagonal fun j => (lam j : ℂ)) = Wᴴ * ρ * W := by
    rw [hρeq]
    simp only [← Matrix.mul_assoc, hWW', Matrix.one_mul]
    rw [Matrix.mul_assoc, hWW', Matrix.mul_one]
  have hpsd : (diagonal fun j => (lam j : ℂ)).PosSemidef := by
    rw [hdiag]; exact hρ.conjTranspose_mul_mul_same W
  rw [hρeq, ← kpow_mul, ← kpow_mul, kpow_diagonal, ← kpow_conjTranspose]
  apply PosSemidef.mul_mul_conjTranspose_same
  rw [posSemidef_diagonal_iff]
  intro a
  exact Finset.prod_nonneg fun r _ => (posSemidef_diagonal_iff.mp hpsd) (a r)

theorem kpow_density {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (k : ℕ) :
    IsDensityMatrix (kpow k ρ) :=
  ⟨kpow_psd hρ.1 k, by rw [trace_kpow, hρ.2, one_pow]⟩

theorem qrac_of_observable {n : ℕ} (ρ : (Fin n → Bool) → Matrix ι ι ℂ)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (V : ℝ) (hV : 0 ≤ V) (k : ℕ) (hVk : 2 * V < k)
    (hobs : ∀ i : Fin n, ∃ O : Matrix ι ι ℂ, O.IsHermitian ∧
      (∀ x, ((O * ρ x).trace).re = if x i then -1 else 1) ∧
      ∀ x, ((O * O * ρ x).trace).re ≤ V) :
    (1 - binEntropy2 (1 - V / k)) * (n : ℝ) ≤ (k : ℝ) * (Nat.clog 2 (Fintype.card ι) : ℝ) := by
  have hk : 0 < k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hp : 1 / 2 < 1 - V / k := by
    have : V / k < 1 / 2 := by rw [div_lt_iff₀ hkr]; linarith
    linarith
  have hp1 : 1 - V / k ≤ 1 := by
    have : 0 ≤ V / k := div_nonneg hV hkr.le
    linarith
  have h := nayak_general (κ := Fin k → ι) (fun x => kpow k (ρ x)) (1 - V / k) hp hp1
    (fun x => kpow_density (hρ x) k) (fun i => by
      obtain ⟨O, hO, hm, hv⟩ := hobs i
      obtain ⟨M, hM, hge⟩ := obs_effect ρ hρ O hO V i hm hv k hk
      refine ⟨M, hM, ?_⟩
      have hsum : ∑ x : Fin n → Bool,
          (if x i then effectProb M (kpow k (ρ x)) else 1 - effectProb M (kpow k (ρ x))) ≥
          ∑ _x : Fin n → Bool, (1 - V / k) := Finset.sum_le_sum fun x _ => hge x
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul] at hsum
      have h2 : (0 : ℝ) < 2 ^ n := by positivity
      calc ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool,
            (if x i then effectProb M (kpow k (ρ x)) else 1 - effectProb M (kpow k (ρ x)))
          ≥ ((2 : ℝ) ^ n)⁻¹ * (((2 ^ n : ℕ) : ℝ) * (1 - V / k)) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr h2.le)
        _ = 1 - V / k := by push_cast; field_simp)
  refine h.trans ?_
  have hc : Nat.clog 2 (Fintype.card (Fin k → ι)) ≤ k * Nat.clog 2 (Fintype.card ι) := by
    apply Nat.clog_le_of_le_pow
    rw [Fintype.card_fun, Fintype.card_fin, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) _) _
  exact_mod_cast hc

end CityITPIR


namespace CityITPIR

open Matrix Finset QAlgorithms

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The complexification of a real matrix. -/
noncomputable abbrev cpx (O : Matrix ι ι ℝ) : Matrix ι ι ℂ := O.map (fun t => (t : ℂ))

/-- The (unnormalized-by-`r`) pure state of a real vector. -/
noncomputable def rstate (r : ℝ) (u : ι → ℝ) : Matrix ι ι ℂ :=
  (r : ℂ) • vecMulVec (fun j => (u j : ℂ)) (star fun j => (u j : ℂ))

theorem trace_cpx_rstate (O : Matrix ι ι ℝ) (r : ℝ) (u : ι → ℝ) :
    (cpx O * rstate r u).trace = ((r * ∑ j, ∑ k, O j k * u k * u j : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rstate, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Matrix.map_apply,
    smul_eq_mul]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem cpx_mul (O O' : Matrix ι ι ℝ) : cpx O * cpx O' = cpx (O * O') :=
  (Matrix.map_mul (f := Complex.ofRealHom)).symm

theorem cpx_hermitian {O : Matrix ι ι ℝ} (h : O.IsSymm) : (cpx O).IsHermitian := by
  ext j k
  simp only [conjTranspose_apply, map_apply, Complex.star_def, Complex.conj_ofReal]
  rw [h.apply j k]

theorem sq_form {O : Matrix ι ι ℝ} (h : O.IsSymm) (u : ι → ℝ) :
    ∑ j, ∑ k, (O * O) j k * u k * u j = ∑ m, (∑ k, O m k * u k) ^ 2 := by
  calc ∑ j, ∑ k, (O * O) j k * u k * u j
      = ∑ j, ∑ k, ∑ m, (O m j * u j) * (O m k * u k) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [mul_apply, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← h.apply m j]
        ring
    _ = ∑ j, ∑ m, ∑ k, (O m j * u j) * (O m k * u k) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ m, ∑ j, ∑ k, (O m j * u j) * (O m k * u k) := Finset.sum_comm
    _ = ∑ m, (∑ k, O m k * u k) ^ 2 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [sq, Finset.sum_mul_sum]

open scoped ComplexOrder in
theorem rstate_density (r : ℝ) (hr : 0 ≤ r) (u : ι → ℝ) (htr : r * ∑ j, u j ^ 2 = 1) :
    IsDensityMatrix (rstate r u) := by
  refine ⟨?_, ?_⟩
  · unfold rstate
    have h := posSemidef_vecMulVec_self_star (fun j => (u j : ℂ))
    exact h.smul (Complex.zero_le_real.mpr hr)
  · have := trace_cpx_rstate (1 : Matrix ι ι ℝ) r u
    have h1 : cpx (1 : Matrix ι ι ℝ) = 1 := by
      ext j k; simp only [one_apply, Matrix.map_apply]; split_ifs <;> simp
    rw [h1, Matrix.one_mul] at this
    rw [this]
    simp only [one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, ← htr]
    simp [sq]

end CityITPIR


namespace CityITPIR

open Matrix Finset QAlgorithms

set_option linter.unusedSectionVars false

variable {I Ω : Type} [Fintype Ω] {Q A : Fin 2 → Type}
  [∀ s, Fintype (Q s)] [∀ s, DecidableEq (Q s)] [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)]

/-- The answer vector `(a, b)` of a 2-server scheme. -/
def pair2 (a : A 0) (b : A 1) : (s : Fin 2) → A s :=
  fun s => Fin.cases a (fun j => Fin.cases b (fun k => k.elim0) j) s

/-- `(-1)^b`. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

/-- Number of random strings sending query `q` to server `s` on index `i`. -/
def cnt (P : Scheme (Fin 2) I Ω Q A) (i : I) (s : Fin 2) (q : Q s) : ℕ :=
  (univ.filter fun ω => P.query i ω s = q).card

/-- Basis of the one-copy state: `(server 0, query, answer)` or `(server 1, query, answer)`. -/
abbrev LIdx (Q A : Fin 2 → Type) := (Q 0 × A 0) ⊕ (Q 1 × A 1)

/-- `√(2|Ω|) · |U(x)⟩ = ∑_s ∑_q √(cnt s q) |s, q, a_s(q, x)⟩`. -/
noncomputable def leeVec (P : Scheme (Fin 2) I Ω Q A) (i0 : I) (x : I → Bool) :
    LIdx Q A → ℝ :=
  Sum.elim (fun p => if p.2 = P.answer 0 p.1 x then Real.sqrt (cnt P i0 0 p.1) else 0)
    (fun p => if p.2 = P.answer 1 p.1 x then Real.sqrt (cnt P i0 1 p.1) else 0)

/-- Off-diagonal block of the observable for index `i`. -/
noncomputable def leeG (P : Scheme (Fin 2) I Ω Q A) (i0 i : I) (p : Q 0 × A 0)
    (p' : Q 1 × A 1) : ℝ :=
  (∑ ω, if P.query i ω 0 = p.1 ∧ P.query i ω 1 = p'.1 then
      sgn (P.recon i ω (pair2 p.2 p'.2)) else 0) /
    (Real.sqrt (cnt P i0 0 p.1) * Real.sqrt (cnt P i0 1 p'.1))

/-- The observable `O_i`. -/
noncomputable def leeObs (P : Scheme (Fin 2) I Ω Q A) (i0 i : I) :
    Matrix (LIdx Q A) (LIdx Q A) ℝ :=
  fromBlocks 0 (of fun p p' => leeG P i0 i p p') (of fun p p' => leeG P i0 i p p')ᵀ 0

theorem leeObs_symm (P : Scheme (Fin 2) I Ω Q A) (i0 i : I) : (leeObs P i0 i).IsSymm :=
  IsSymm.fromBlocks (by simp [IsSymm]) rfl (by simp [IsSymm])

theorem cnt_eq (P : Scheme (Fin 2) I Ω Q A) (hp : P.Private) (i i0 : I) (s : Fin 2)
    (q : Q s) : cnt P i s q = cnt P i0 s q := hp s i i0 q

theorem cnt_zero (P : Scheme (Fin 2) I Ω Q A) (hp : P.Private) (i i0 : I) (s : Fin 2)
    (q : Q s) (h : cnt P i0 s q = 0) (ω : Ω) : P.query i ω s ≠ q := by
  intro hq
  rw [← cnt_eq P hp i i0, cnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  exact h (Finset.mem_univ ω) hq

theorem sum_cnt (P : Scheme (Fin 2) I Ω Q A) (i0 : I) (s : Fin 2) :
    ∑ q, (cnt P i0 s q : ℝ) = Fintype.card Ω := by
  have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset Ω)) (t := (univ : Finset (Q s)))
    (f := fun ω => P.query i0 ω s) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at this
  rw [this]; push_cast
  rfl

theorem row0 (P : Scheme (Fin 2) I Ω Q A) (hp : P.Private) (i0 i : I) (x : I → Bool)
    (q : Q 0) (a : A 0) :
    ∑ p' : Q 1 × A 1, leeG P i0 i (q, a) p' * leeVec P i0 x (Sum.inr p') =
      (∑ ω, if P.query i ω 0 = q then
        sgn (P.recon i ω (pair2 a (P.answer 1 (P.query i ω 1) x))) else 0) /
        Real.sqrt (cnt P i0 0 q) := by
  rw [Fintype.sum_prod_type]
  simp only [leeVec, Sum.elim_inr, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  have hterm : ∀ q' : Q 1, leeG P i0 i (q, a) (q', P.answer 1 q' x) *
      Real.sqrt (cnt P i0 1 q') = ∑ ω, if P.query i ω 0 = q ∧ P.query i ω 1 = q' then
        sgn (P.recon i ω (pair2 a (P.answer 1 (P.query i ω 1) x))) /
          Real.sqrt (cnt P i0 0 q) else 0 := by
    intro q'
    by_cases hz : cnt P i0 1 q' = 0
    · rw [hz]; simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero]
      symm
      refine Finset.sum_eq_zero fun ω _ => ?_
      rw [if_neg]
      exact fun h => cnt_zero P hp i i0 1 q' hz ω h.2
    · have hb : Real.sqrt (cnt P i0 1 q') ≠ 0 := by
        rw [Real.sqrt_ne_zero']; exact_mod_cast Nat.pos_of_ne_zero hz
      unfold leeG
      rw [← div_div, div_mul_cancel₀ _ hb, Finset.sum_div]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs with h
      · rw [h.2]
      · simp
  rw [Finset.sum_congr rfl fun q' _ => hterm q', Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hA : P.query i ω 0 = q
  · simp [hA]
  · simp [hA]

theorem row1 (P : Scheme (Fin 2) I Ω Q A) (hp : P.Private) (i0 i : I) (x : I → Bool)
    (q' : Q 1) (a' : A 1) :
    ∑ p : Q 0 × A 0, leeG P i0 i p (q', a') * leeVec P i0 x (Sum.inl p) =
      (∑ ω, if P.query i ω 1 = q' then
        sgn (P.recon i ω (pair2 (P.answer 0 (P.query i ω 0) x) a')) else 0) /
        Real.sqrt (cnt P i0 1 q') := by
  rw [Fintype.sum_prod_type]
  simp only [leeVec, Sum.elim_inl, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  have hterm : ∀ q : Q 0, leeG P i0 i (q, P.answer 0 q x) (q', a') *
      Real.sqrt (cnt P i0 0 q) = ∑ ω, if P.query i ω 1 = q' ∧ P.query i ω 0 = q then
        sgn (P.recon i ω (pair2 (P.answer 0 (P.query i ω 0) x) a')) /
          Real.sqrt (cnt P i0 1 q') else 0 := by
    intro q
    by_cases hz : cnt P i0 0 q = 0
    · rw [hz]; simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero]
      symm
      refine Finset.sum_eq_zero fun ω _ => ?_
      rw [if_neg]
      exact fun h => cnt_zero P hp i i0 0 q hz ω h.2
    · have hb : Real.sqrt (cnt P i0 0 q) ≠ 0 := by
        rw [Real.sqrt_ne_zero']; exact_mod_cast Nat.pos_of_ne_zero hz
      unfold leeG
      rw [mul_comm (Real.sqrt _) (Real.sqrt _), ← div_div, div_mul_cancel₀ _ hb, Finset.sum_div]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : P.query i ω 1 = q' ∧ P.query i ω 0 = q
      · rw [if_pos ⟨h.2, h.1⟩, if_pos h, h.2]
      · rw [if_neg (fun h' => h ⟨h'.2, h'.1⟩), if_neg h]; simp
  rw [Finset.sum_congr rfl fun q _ => hterm q, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hA : P.query i ω 1 = q'
  · simp [hA]
  · simp [hA]

theorem recon_pair (P : Scheme (Fin 2) I Ω Q A) (hc : P.Correct) (x : I → Bool) (i : I)
    (ω : Ω) : P.recon i ω (pair2 (P.answer 0 (P.query i ω 0) x)
      (P.answer 1 (P.query i ω 1) x)) = x i := by
  have h := hc x i ω
  rw [Scheme.output] at h
  rw [← h]
  congr 1
  funext s
  fin_cases s <;> rfl

theorem rs_inl (P : Scheme (Fin 2) I Ω Q A) (i0 i : I) (u : LIdx Q A → ℝ) (p : Q 0 × A 0) :
    ∑ k, leeObs P i0 i (Sum.inl p) k * u k = ∑ p', leeG P i0 i p p' * u (Sum.inr p') := by
  simp [leeObs, Fintype.sum_sum_type]

theorem rs_inr (P : Scheme (Fin 2) I Ω Q A) (i0 i : I) (u : LIdx Q A → ℝ) (p' : Q 1 × A 1) :
    ∑ k, leeObs P i0 i (Sum.inr p') k * u k = ∑ p, leeG P i0 i p p' * u (Sum.inl p) := by
  simp [leeObs, Fintype.sum_sum_type]

/-- Collapsing `∑_q (∑_ω [q_s(ω) = q] f ω q) / √c_q · √c_q` to `∑_ω f ω (q_s(ω))`. -/
theorem collapse (P : Scheme (Fin 2) I Ω Q A) (hp : P.Private) (i0 i : I) (s : Fin 2)
    (f : Ω → Q s → ℝ) :
    ∑ q, (∑ ω, if P.query i ω s = q then f ω q else 0) / Real.sqrt (cnt P i0 s q) *
      Real.sqrt (cnt P i0 s q) = ∑ ω, f ω (P.query i ω s) := by
  have h : ∀ q, (∑ ω, if P.query i ω s = q then f ω q else 0) / Real.sqrt (cnt P i0 s q) *
      Real.sqrt (cnt P i0 s q) = ∑ ω, if P.query i ω s = q then f ω (P.query i ω s) else 0 := by
    intro q
    by_cases hz : cnt P i0 s q = 0
    · rw [hz]; simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero]
      symm
      refine Finset.sum_eq_zero fun ω _ => ?_
      rw [if_neg (cnt_zero P hp i i0 s q hz ω)]
    · have hb : Real.sqrt (cnt P i0 s q) ≠ 0 := by
        rw [Real.sqrt_ne_zero']; exact_mod_cast Nat.pos_of_ne_zero hz
      rw [div_mul_cancel₀ _ hb]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs with h' <;> simp [h']
  rw [Finset.sum_congr rfl fun q _ => h q, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp

theorem lee_mean (P : Scheme (Fin 2) I Ω Q A) (hc : P.Correct) (hp : P.Private) (i0 i : I)
    (x : I → Bool) :
    ∑ j, ∑ k, leeObs P i0 i j k * leeVec P i0 x k * leeVec P i0 x j =
      2 * Fintype.card Ω * sgn (x i) := by
  have e1 : ∀ j, ∑ k, leeObs P i0 i j k * leeVec P i0 x k * leeVec P i0 x j =
      (∑ k, leeObs P i0 i j k * leeVec P i0 x k) * leeVec P i0 x j := fun j => by
    rw [Finset.sum_mul]
  simp only [e1]
  rw [Fintype.sum_sum_type]
  simp only [rs_inl, rs_inr, row0 P hp, row1 P hp]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [leeVec, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [collapse P hp i0 i 0 (fun ω q => sgn (P.recon i ω (pair2 (P.answer 0 q x)
      (P.answer 1 (P.query i ω 1) x)))),
    collapse P hp i0 i 1 (fun ω q => sgn (P.recon i ω (pair2 (P.answer 0 (P.query i ω 0) x)
      (P.answer 1 q x))))]
  simp only [recon_pair P hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem row_sq_le (P : Scheme (Fin 2) I Ω Q A) (hp : P.Private) (i0 i : I) (s : Fin 2)
    (q : Q s) (f : Ω → ℝ) (hf : ∀ ω, |f ω| = 1) :
    ((∑ ω, if P.query i ω s = q then f ω else 0) / Real.sqrt (cnt P i0 s q)) ^ 2 ≤
      cnt P i0 s q := by
  have hS : |∑ ω, if P.query i ω s = q then f ω else 0| ≤ cnt P i0 s q := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← cnt_eq P hp i i0, cnt, Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs <;> simp [hf]
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rcases (Nat.cast_nonneg (α := ℝ) (cnt P i0 s q)).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · rw [div_le_iff₀ h0]
    have := sq_abs (∑ ω, if P.query i ω s = q then f ω else 0)
    rw [← this]
    nlinarith [abs_nonneg (∑ ω, if P.query i ω s = q then f ω else 0)]

theorem lee_var (P : Scheme (Fin 2) I Ω Q A) (hp : P.Private) (i0 i : I) (x : I → Bool) :
    ∑ m, (∑ k, leeObs P i0 i m k * leeVec P i0 x k) ^ 2 ≤
      (Fintype.card (A 0) + Fintype.card (A 1)) * Fintype.card Ω := by
  rw [Fintype.sum_sum_type]
  simp only [rs_inl, rs_inr, row0 P hp, row1 P hp]
  have h0 : ∑ p : Q 0 × A 0, ((∑ ω, if P.query i ω 0 = p.1 then
      sgn (P.recon i ω (pair2 p.2 (P.answer 1 (P.query i ω 1) x))) else 0) /
        Real.sqrt (cnt P i0 0 p.1)) ^ 2 ≤ Fintype.card (A 0) * Fintype.card Ω := by
    refine (Finset.sum_le_sum fun p _ => row_sq_le P hp i0 i 0 p.1 _
      fun ω => abs_sgn _).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, sum_cnt, mul_comm]
  have h1 : ∑ p : Q 1 × A 1, ((∑ ω, if P.query i ω 1 = p.1 then
      sgn (P.recon i ω (pair2 (P.answer 0 (P.query i ω 0) x) p.2)) else 0) /
        Real.sqrt (cnt P i0 1 p.1)) ^ 2 ≤ Fintype.card (A 1) * Fintype.card Ω := by
    refine (Finset.sum_le_sum fun p _ => row_sq_le P hp i0 i 1 p.1 _
      fun ω => abs_sgn _).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, sum_cnt, mul_comm]
  exact (add_le_add h0 h1).trans (le_of_eq (by ring))

theorem lee_norm (P : Scheme (Fin 2) I Ω Q A) (i0 : I) (x : I → Bool) :
    ∑ j, leeVec P i0 x j ^ 2 = 2 * Fintype.card Ω := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, leeVec, Sum.elim_inl, Sum.elim_inr]
  simp only [ite_pow, Real.sq_sqrt (Nat.cast_nonneg _), Finset.sum_ite_eq', Finset.mem_univ,
    if_true, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [sum_cnt, sum_cnt]; ring

end CityITPIR


namespace CityITPIR

open Finset

set_option linter.unusedSectionVars false

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Weight of the random subset `S` when each `a` is included independently w.p. `p a`. -/
noncomputable def wt (p : α → ℝ) (S : α → Bool) : ℝ := ∏ a, if S a then p a else 1 - p a

theorem wt_nonneg {p : α → ℝ} (h0 : ∀ a, 0 ≤ p a) (h1 : ∀ a, p a ≤ 1) (S : α → Bool) :
    0 ≤ wt p S :=
  Finset.prod_nonneg fun a _ => by split_ifs <;> linarith [h0 a, h1 a]

theorem sum_wt_prod (p : α → ℝ) (G : α → Bool → ℝ) :
    ∑ S : α → Bool, wt p S * ∏ a, G a (S a) =
      ∏ a, (p a * G a true + (1 - p a) * G a false) := by
  have h : ∀ S : α → Bool, wt p S * ∏ a, G a (S a) =
      ∏ a, ((if S a then p a else 1 - p a) * G a (S a)) := by
    intro S; rw [wt, ← Finset.prod_mul_distrib]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun a (b : Bool) => (if b then p a else 1 - p a) * G a b)]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool]
  simp

theorem sum_wt (p : α → ℝ) : ∑ S : α → Bool, wt p S = 1 := by
  have := sum_wt_prod p (fun _ _ => 1)
  simpa using this

theorem sum_wt_one (p : α → ℝ) (a : α) (g : Bool → ℝ) :
    ∑ S : α → Bool, wt p S * g (S a) = p a * g true + (1 - p a) * g false := by
  have := sum_wt_prod p (fun c b => if c = a then g b else 1)
  simp only [Finset.prod_ite_eq', Finset.mem_univ, if_true] at this
  rw [this]
  rw [Finset.prod_eq_single a]
  · simp
  · intro c _ hc; simp [hc]
  · simp

theorem sum_wt_two (p : α → ℝ) (a b : α) (hab : a ≠ b) (g h : Bool → ℝ) :
    ∑ S : α → Bool, wt p S * (g (S a) * h (S b)) =
      (p a * g true + (1 - p a) * g false) * (p b * h true + (1 - p b) * h false) := by
  have := sum_wt_prod p (fun c x => (if c = a then g x else 1) * (if c = b then h x else 1))
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true] at this
  rw [this, ← Finset.prod_erase_mul _ _ (Finset.mem_univ a),
    ← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
  rw [Finset.prod_eq_one]
  · simp [hab, hab.symm]; ring
  · intro c hc
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    simp [hca, hcb]

/-- The importance-weighted indicator `[a ∈ S] / p a`. -/
noncomputable def zv (p : α → ℝ) (a : α) (S : α → Bool) : ℝ := if S a then (p a)⁻¹ else 0

theorem sum_wt_zv (p : α → ℝ) (a : α) (ha : p a ≠ 0) :
    ∑ S : α → Bool, wt p S * zv p a S = 1 := by
  have := sum_wt_one p a (fun b => if b then (p a)⁻¹ else 0)
  simp only [zv]
  rw [this]; simp [ha]

theorem sum_wt_zv_zv (p : α → ℝ) (a b : α) (ha : p a ≠ 0) (hb : p b ≠ 0) :
    ∑ S : α → Bool, wt p S * (zv p a S * zv p b S) = if a = b then (p a)⁻¹ else 1 := by
  by_cases hab : a = b
  · subst hab
    have := sum_wt_one p a (fun b => if b then (p a)⁻¹ * (p a)⁻¹ else 0)
    simp only [zv]
    rw [show (∑ S : α → Bool, wt p S * ((if S a = true then (p a)⁻¹ else 0) *
        if S a = true then (p a)⁻¹ else 0)) = ∑ S : α → Bool, wt p S *
        (if S a = true then (p a)⁻¹ * (p a)⁻¹ else 0) from
      Finset.sum_congr rfl fun S _ => by split_ifs <;> simp]
    rw [this]; simp; field_simp
  · rw [if_neg hab]
    have := sum_wt_two p a b hab (fun b' => if b' then (p a)⁻¹ else 0)
      (fun b' => if b' then (p b)⁻¹ else 0)
    simp only [zv]
    rw [this]; simp [ha, hb]

theorem zv_nonneg {p : α → ℝ} (h0 : ∀ a, 0 ≤ p a) (a : α) (S : α → Bool) : 0 ≤ zv p a S := by
  unfold zv; split_ifs
  · exact inv_nonneg.mpr (h0 a)
  · exact le_rfl

theorem sum_wt_card (p : α → ℝ) :
    ∑ S : α → Bool, wt p S * ((univ.filter fun a => S a = true).card : ℝ) = ∑ a, p a := by
  have h : ∀ S : α → Bool, ((univ.filter fun a => S a = true).card : ℝ) =
      ∑ a, if S a then 1 else 0 := fun S => by
    rw [Finset.card_filter]; push_cast; rfl
  simp_rw [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := sum_wt_one p a (fun b => if b then 1 else 0)
  simpa using this

end CityITPIR


namespace CityITPIR

open Finset

set_option linter.unusedSectionVars false

variable {n : ℕ} {Ω : Type} [Fintype Ω] {Q A : Fin 2 → Type}
  [∀ s, Fintype (Q s)] [∀ s, DecidableEq (Q s)] [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)]

/-- Indices recoverable from the answers to the queries in `S0 × S1`. -/
def hitSet (P : Scheme (Fin 2) (Fin n) Ω Q A) (S0 : Finset (Q 0)) (S1 : Finset (Q 1)) :
    Finset (Fin n) :=
  univ.filter fun i => ∃ ω, P.query i ω 0 ∈ S0 ∧ P.query i ω 1 ∈ S1

theorem hitSet_card (P : Scheme (Fin 2) (Fin n) Ω Q A) (hc : P.Correct) (S0 : Finset (Q 0))
    (S1 : Finset (Q 1)) :
    (hitSet P S0 S1).card ≤
      Nat.clog 2 (Fintype.card (A 0)) * S0.card + Nat.clog 2 (Fintype.card (A 1)) * S1.card := by
  classical
  set T := hitSet P S0 S1
  let ext : (↥T → Bool) → Fin n → Bool := fun y i => if h : i ∈ T then y ⟨i, h⟩ else false
  let G : (↥T → Bool) → (↥S0 → A 0) × (↥S1 → A 1) := fun y =>
    (fun q => P.answer 0 q.1 (ext y), fun q => P.answer 1 q.1 (ext y))
  have hG : Function.Injective G := by
    intro y y' hyy
    funext ⟨i, hi⟩
    obtain ⟨ω, h0, h1⟩ := (Finset.mem_filter.mp hi).2
    have e0 : P.answer 0 (P.query i ω 0) (ext y) = P.answer 0 (P.query i ω 0) (ext y') :=
      congrFun (congrArg Prod.fst hyy) ⟨_, h0⟩
    have e1 : P.answer 1 (P.query i ω 1) (ext y) = P.answer 1 (P.query i ω 1) (ext y') :=
      congrFun (congrArg Prod.snd hyy) ⟨_, h1⟩
    have r := recon_pair P hc (ext y) i ω
    have r' := recon_pair P hc (ext y') i ω
    rw [e0, e1, r'] at r
    simp only [ext, dif_pos hi] at r
    exact r.symm
  have hcard := Fintype.card_le_of_injective G hG
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at hcard
  have hA0 := Nat.le_pow_clog (by norm_num : 1 < 2) (Fintype.card (A 0))
  have hA1 := Nat.le_pow_clog (by norm_num : 1 < 2) (Fintype.card (A 1))
  have h2 : 2 ^ T.card ≤ 2 ^ (Nat.clog 2 (Fintype.card (A 0)) * S0.card +
      Nat.clog 2 (Fintype.card (A 1)) * S1.card) := by
    refine hcard.trans ?_
    rw [pow_add, pow_mul, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hA0 _) (Nat.pow_le_pow_left hA1 _)
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2

/-! ### Random query subsets -/

/-- The joint expectation over independent random subsets `S0 ⊆ Q 0`, `S1 ⊆ Q 1`. -/
noncomputable def ex2 {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (p0 : α → ℝ) (p1 : β → ℝ)
    (f : (α → Bool) → (β → Bool) → ℝ) : ℝ :=
  ∑ S : (α → Bool) × (β → Bool), wt p0 S.1 * wt p1 S.2 * f S.1 S.2

theorem ex2_sep {α β κ : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (p0 : α → ℝ) (p1 : β → ℝ)
    (K : Finset κ) (f : κ → (α → Bool) → ℝ) (g : κ → (β → Bool) → ℝ) :
    ex2 p0 p1 (fun S0 S1 => ∑ k ∈ K, f k S0 * g k S1) =
      ∑ k ∈ K, (∑ S0, wt p0 S0 * f k S0) * (∑ S1, wt p1 S1 * g k S1) := by
  unfold ex2
  rw [Fintype.sum_prod_type]
  calc ∑ S0, ∑ S1, wt p0 S0 * wt p1 S1 * ∑ k ∈ K, f k S0 * g k S1
      = ∑ S0, ∑ S1, ∑ k ∈ K, (wt p0 S0 * f k S0) * (wt p1 S1 * g k S1) := by
        refine Finset.sum_congr rfl fun S0 _ => Finset.sum_congr rfl fun S1 _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ S0, ∑ k ∈ K, ∑ S1, (wt p0 S0 * f k S0) * (wt p1 S1 * g k S1) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k ∈ K, ∑ S0, ∑ S1, (wt p0 S0 * f k S0) * (wt p1 S1 * g k S1) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ => (Finset.sum_mul_sum _ _ _ _).symm

theorem ex2_mono {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {p0 : α → ℝ} {p1 : β → ℝ}
    (h0 : ∀ a, 0 ≤ p0 a) (h1 : ∀ a, p0 a ≤ 1) (h0' : ∀ b, 0 ≤ p1 b) (h1' : ∀ b, p1 b ≤ 1)
    {f g : (α → Bool) → (β → Bool) → ℝ} (h : ∀ S0 S1, f S0 S1 ≤ g S0 S1) :
    ex2 p0 p1 f ≤ ex2 p0 p1 g :=
  Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (h _ _)
    (mul_nonneg (wt_nonneg h0 h1 _) (wt_nonneg h0' h1' _))

/-- Inclusion probabilities `p_s(q) = min(1, D · μ_s(q))`. -/
noncomputable def ktp (P : Scheme (Fin 2) (Fin n) Ω Q A) (i0 : Fin n) (D : ℝ) (s : Fin 2)
    (q : Q s) : ℝ :=
  min 1 (D * cnt P i0 s q / Fintype.card Ω)

theorem ktp_nonneg (P : Scheme (Fin 2) (Fin n) Ω Q A) (i0 : Fin n) {D : ℝ} (hD : 0 ≤ D)
    (s : Fin 2) (q : Q s) : 0 ≤ ktp P i0 D s q :=
  le_min zero_le_one (by positivity)

theorem ktp_le_one (P : Scheme (Fin 2) (Fin n) Ω Q A) (i0 : Fin n) (D : ℝ) (s : Fin 2)
    (q : Q s) : ktp P i0 D s q ≤ 1 := min_le_left _ _

theorem ktp_pos (P : Scheme (Fin 2) (Fin n) Ω Q A) (hp : P.Private) (i0 i : Fin n) {D : ℝ}
    (hD : 0 < D) (s : Fin 2) (ω : Ω) : 0 < ktp P i0 D s (P.query i ω s) := by
  have hc : 0 < cnt P i0 s (P.query i ω s) := by
    rw [← cnt_eq P hp i i0, cnt]
    exact Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hΩ : (0 : ℝ) < Fintype.card Ω := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨ω⟩
  exact lt_min zero_lt_one (by positivity)

theorem ktp_inv_le (P : Scheme (Fin 2) (Fin n) Ω Q A) (i0 : Fin n) {D : ℝ} (hD : 0 < D)
    (s : Fin 2) (q : Q s) (hc : 0 < cnt P i0 s q) (hΩ : (0 : ℝ) < Fintype.card Ω) :
    (ktp P i0 D s q)⁻¹ ≤ 1 + Fintype.card Ω / (D * cnt P i0 s q) := by
  have hc' : (0 : ℝ) < cnt P i0 s q := by exact_mod_cast hc
  unfold ktp
  rcases le_total 1 (D * cnt P i0 s q / Fintype.card Ω) with h | h
  · rw [min_eq_left h, inv_one]
    have : 0 ≤ (Fintype.card Ω : ℝ) / (D * cnt P i0 s q) := by positivity
    linarith
  · rw [min_eq_right h, inv_div]
    have : (Fintype.card Ω : ℝ) / (D * cnt P i0 s q) ≥ 0 := by positivity
    linarith

/-- The second-moment random variable `Y_i`. -/
noncomputable def ktY (P : Scheme (Fin 2) (Fin n) Ω Q A) (i0 i : Fin n) (D : ℝ)
    (S0 : Q 0 → Bool) (S1 : Q 1 → Bool) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, zv (ktp P i0 D 0) (P.query i ω 0) S0 *
    zv (ktp P i0 D 1) (P.query i ω 1) S1

theorem ktY_mean (P : Scheme (Fin 2) (Fin n) Ω Q A) (hp : P.Private) [Nonempty Ω]
    (i0 i : Fin n) {D : ℝ} (hD : 0 < D) :
    ex2 (ktp P i0 D 0) (ktp P i0 D 1) (ktY P i0 i D) = 1 := by
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have : ktY P i0 i D = fun S0 S1 => ∑ ω ∈ univ,
      ((Fintype.card Ω : ℝ)⁻¹ * zv (ktp P i0 D 0) (P.query i ω 0) S0) *
        zv (ktp P i0 D 1) (P.query i ω 1) S1 := by
    funext S0 S1; rw [ktY, Finset.mul_sum]; simp only [mul_assoc]
  rw [this, ex2_sep]
  have key : ∀ ω, (∑ S0, wt (ktp P i0 D 0) S0 * ((Fintype.card Ω : ℝ)⁻¹ *
      zv (ktp P i0 D 0) (P.query i ω 0) S0)) *
      (∑ S1, wt (ktp P i0 D 1) S1 * zv (ktp P i0 D 1) (P.query i ω 1) S1) =
      (Fintype.card Ω : ℝ)⁻¹ := by
    intro ω
    rw [show (∑ S0, wt (ktp P i0 D 0) S0 * ((Fintype.card Ω : ℝ)⁻¹ *
        zv (ktp P i0 D 0) (P.query i ω 0) S0)) = (Fintype.card Ω : ℝ)⁻¹ *
        ∑ S0, wt (ktp P i0 D 0) S0 * zv (ktp P i0 D 0) (P.query i ω 0) S0 from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      sum_wt_zv _ _ (ktp_pos P hp i0 i hD 0 ω).ne',
      sum_wt_zv _ _ (ktp_pos P hp i0 i hD 1 ω).ne']
    ring
  rw [Finset.sum_congr rfl fun ω _ => key ω]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem sum_comp_query (P : Scheme (Fin 2) (Fin n) Ω Q A) (i : Fin n) (s : Fin 2)
    (f : Q s → ℝ) : ∑ ω, f (P.query i ω s) = ∑ q, (cnt P i s q : ℝ) * f q := by
  rw [← Finset.sum_fiberwise' (s := univ) (g := fun ω => P.query i ω s) f]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, cnt]

theorem sum_inv_cnt (P : Scheme (Fin 2) (Fin n) Ω Q A) (hp : P.Private) (i0 i : Fin n)
    (s : Fin 2) : ∑ ω, ((cnt P i0 s (P.query i ω s) : ℝ))⁻¹ ≤ Fintype.card (Q s) := by
  rw [sum_comp_query P i s (fun q => ((cnt P i0 s q : ℝ))⁻¹)]
  have : ∀ q, (cnt P i s q : ℝ) * ((cnt P i0 s q : ℝ))⁻¹ ≤ 1 := fun q => by
    rw [cnt_eq P hp i i0]
    rcases (Nat.cast_nonneg (α := ℝ) (cnt P i0 s q)).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [mul_inv_cancel₀ h.ne']
  calc ∑ q, (cnt P i s q : ℝ) * ((cnt P i0 s q : ℝ))⁻¹ ≤ ∑ _q : Q s, (1 : ℝ) :=
        Finset.sum_le_sum fun q _ => this q
    _ = Fintype.card (Q s) := by simp

/-- `∑_{ω'} [q_s(ω) = q_s(ω')] K = K · cnt`. -/
theorem sum_same (P : Scheme (Fin 2) (Fin n) Ω Q A) (i : Fin n) (s : Fin 2) (ω : Ω) (K : ℝ) :
    ∑ ω', (if P.query i ω s = P.query i ω' s then K else 0) =
      K * cnt P i s (P.query i ω s) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, cnt]
  congr 3
  ext ω'; simp [eq_comm]

theorem ktY_sq (P : Scheme (Fin 2) (Fin n) Ω Q A) (i0 i : Fin n) (D : ℝ) :
    (fun S0 S1 => ktY P i0 i D S0 S1 ^ 2) = fun S0 S1 => ∑ k ∈ (univ : Finset (Ω × Ω)),
      ((Fintype.card Ω : ℝ)⁻¹ ^ 2 * (zv (ktp P i0 D 0) (P.query i k.1 0) S0 *
        zv (ktp P i0 D 0) (P.query i k.2 0) S0)) *
      (zv (ktp P i0 D 1) (P.query i k.1 1) S1 * zv (ktp P i0 D 1) (P.query i k.2 1) S1) := by
  funext S0 S1
  rw [ktY, mul_pow, sq (∑ ω, _), Finset.sum_mul_sum, ← Finset.univ_product_univ,
    Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω' _ => by ring

theorem ktY_second (P : Scheme (Fin 2) (Fin n) Ω Q A) (hp : P.Private) [Nonempty Ω]
    (i0 i : Fin n) {D : ℝ} (hD : 0 < D)
    (hD2 : ((min (Fintype.card (Q 0)) (Fintype.card (Q 1)) : ℕ) : ℝ) ≤ D ^ 2) :
    ex2 (ktp P i0 D 0) (ktp P i0 D 1) (fun S0 S1 => ktY P i0 i D S0 S1 ^ 2) ≤ 2 + 2 / D := by
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  set N : ℝ := ((Fintype.card Ω : ℕ) : ℝ) with hN
  rw [ktY_sq, ex2_sep]
  -- the two-point expectations
  set c : (s : Fin 2) → Q s → ℝ := fun s q => (cnt P i0 s q : ℝ) with hcdef
  have hcpos : ∀ (s : Fin 2) (ω : Ω), 0 < c s (P.query i ω s) := fun s ω => by
    have h : 0 < cnt P i s (P.query i ω s) :=
      Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    rw [cnt_eq P hp i i0] at h
    simp only [hcdef]
    exact_mod_cast h
  set e : (s : Fin 2) → Ω × Ω → ℝ := fun s k =>
    if P.query i k.1 s = P.query i k.2 s then N / (D * c s (P.query i k.1 s)) else 0 with hedef
  have he0 : ∀ s k, 0 ≤ e s k := fun s k => by
    simp only [hedef]; split_ifs
    · exact div_nonneg hΩ.le (mul_nonneg hD.le (hcpos s k.1).le)
    · exact le_rfl
  have hzz : ∀ (s : Fin 2) (k : Ω × Ω), ∑ S, wt (ktp P i0 D s) S *
      (zv (ktp P i0 D s) (P.query i k.1 s) S * zv (ktp P i0 D s) (P.query i k.2 s) S) ≤
        1 + e s k ∧ 0 ≤ ∑ S, wt (ktp P i0 D s) S *
      (zv (ktp P i0 D s) (P.query i k.1 s) S * zv (ktp P i0 D s) (P.query i k.2 s) S) := by
    intro s k
    rw [sum_wt_zv_zv _ _ _ (ktp_pos P hp i0 i hD s k.1).ne' (ktp_pos P hp i0 i hD s k.2).ne']
    simp only [hedef]
    split_ifs with h
    · refine ⟨ktp_inv_le P i0 hD s _ ?_ hΩ, inv_nonneg.mpr (ktp_nonneg P i0 hD.le s _)⟩
      have := hcpos s k.1
      simp only [hcdef] at this
      exact_mod_cast this
    · exact ⟨by linarith, zero_le_one⟩
  have hterm : ∀ k : Ω × Ω, (∑ S0, wt (ktp P i0 D 0) S0 * (N⁻¹ ^ 2 *
      (zv (ktp P i0 D 0) (P.query i k.1 0) S0 * zv (ktp P i0 D 0) (P.query i k.2 0) S0))) *
      (∑ S1, wt (ktp P i0 D 1) S1 *
      (zv (ktp P i0 D 1) (P.query i k.1 1) S1 * zv (ktp P i0 D 1) (P.query i k.2 1) S1)) ≤
      N⁻¹ ^ 2 * ((1 + e 0 k) * (1 + e 1 k)) := by
    intro k
    rw [show (∑ S0, wt (ktp P i0 D 0) S0 * (N⁻¹ ^ 2 *
      (zv (ktp P i0 D 0) (P.query i k.1 0) S0 * zv (ktp P i0 D 0) (P.query i k.2 0) S0))) =
      N⁻¹ ^ 2 * ∑ S0, wt (ktp P i0 D 0) S0 *
      (zv (ktp P i0 D 0) (P.query i k.1 0) S0 * zv (ktp P i0 D 0) (P.query i k.2 0) S0) from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul (hzz 0 k).1 (hzz 1 k).1 (hzz 1 k).2 (by linarith [he0 0 k])
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  rw [← Finset.mul_sum]
  -- the four sums
  have hsum_e : ∀ s : Fin 2, ∑ k : Ω × Ω, e s k = N ^ 2 / D := by
    intro s
    rw [← Finset.univ_product_univ, Finset.sum_product]
    simp only [hedef]
    rw [Finset.sum_congr rfl fun ω _ => sum_same P i s ω _]
    rw [Finset.sum_congr rfl fun ω _ => show N / (D * c s (P.query i ω s)) *
        (cnt P i s (P.query i ω s) : ℝ) = N / D from by
      rw [cnt_eq P hp i i0]
      have := (hcpos s ω).ne'
      simp only [hcdef] at this ⊢
      field_simp]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hN]; ring
  have hsum_ee : ∑ k : Ω × Ω, e 0 k * e 1 k ≤
      N ^ 2 / D ^ 2 * ((min (Fintype.card (Q 0)) (Fintype.card (Q 1)) : ℕ) : ℝ) := by
    have bound : ∀ (s t : Fin 2), s ≠ t →
        ∑ k : Ω × Ω, e s k * e t k ≤ N ^ 2 / D ^ 2 * Fintype.card (Q t) := by
      intro s t _
      have hk : ∀ k : Ω × Ω, e s k * e t k ≤ if P.query i k.1 s = P.query i k.2 s then
          N ^ 2 / (D ^ 2 * (c s (P.query i k.1 s) * c t (P.query i k.1 t))) else 0 := by
        intro k
        simp only [hedef]
        have h1 := hcpos s k.1
        have h2 := hcpos t k.1
        split_ifs with hs ht
        · rw [div_mul_div_comm]; apply le_of_eq; congr 1 <;> ring
        · simp only [mul_zero]; positivity
        · simp
        · simp
      refine (Finset.sum_le_sum fun k _ => hk k).trans
        (le_of_eq_of_le (b := N ^ 2 / D ^ 2 * ∑ ω, (c t (P.query i ω t))⁻¹) ?_ ?_)
      · rw [← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        dsimp only
        rw [sum_same P i s ω, cnt_eq P hp i i0]
        have := (hcpos s ω).ne'
        have := (hcpos t ω).ne'
        simp only [hcdef] at *
        field_simp
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact sum_inv_cnt P hp i0 i t
    rcases le_total (Fintype.card (Q 0)) (Fintype.card (Q 1)) with h | h
    · rw [min_eq_left h]
      have := bound 1 0 (by decide)
      simpa only [mul_comm (e 1 _)] using this
    · rw [min_eq_right h]
      exact_mod_cast bound 0 1 (by decide)
  have hexp : ∑ k : Ω × Ω, (1 + e 0 k) * (1 + e 1 k) =
      N ^ 2 + ∑ k, e 0 k + ∑ k, e 1 k + ∑ k, e 0 k * e 1 k := by
    simp only [add_mul, one_mul, mul_add, mul_one, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
    rw [hN]; push_cast; ring
  rw [hexp, hsum_e 0, hsum_e 1]
  have hmin : N ^ 2 / D ^ 2 * (min (Fintype.card (Q 0)) (Fintype.card (Q 1)) : ℕ) ≤ N ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hD2 (by positivity)
  have hfin : N⁻¹ ^ 2 * (N ^ 2 + N ^ 2 / D + N ^ 2 / D + N ^ 2) = 2 + 2 / D := by
    field_simp; ring
  calc N⁻¹ ^ 2 * (N ^ 2 + N ^ 2 / D + N ^ 2 / D + ∑ k, e 0 k * e 1 k)
      ≤ N⁻¹ ^ 2 * (N ^ 2 + N ^ 2 / D + N ^ 2 / D + N ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := hsum_ee.trans hmin
        linarith
    _ = 2 + 2 / D := hfin

/-- Indicator that index `i` is recoverable from the answers on `S0 × S1`. -/
noncomputable def hitI (P : Scheme (Fin 2) (Fin n) Ω Q A) (i : Fin n) (S0 : Q 0 → Bool)
    (S1 : Q 1 → Bool) : ℝ :=
  if i ∈ hitSet P (univ.filter fun q => S0 q = true) (univ.filter fun q => S1 q = true) then 1
    else 0

theorem ktY_eq_zero (P : Scheme (Fin 2) (Fin n) Ω Q A) (i0 i : Fin n) (D : ℝ)
    (S0 : Q 0 → Bool) (S1 : Q 1 → Bool)
    (h : i ∉ hitSet P (univ.filter fun q => S0 q = true) (univ.filter fun q => S1 q = true)) :
    ktY P i0 i D S0 S1 = 0 := by
  rw [ktY, Finset.sum_eq_zero, mul_zero]
  intro ω _
  unfold zv
  by_cases h0 : S0 (P.query i ω 0) = true
  · by_cases h1 : S1 (P.query i ω 1) = true
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω, by simpa using h0,
        by simpa using h1⟩) h
    · simp [h1]
  · simp [h0]

theorem ktY_nonneg (P : Scheme (Fin 2) (Fin n) Ω Q A) (i0 i : Fin n) {D : ℝ} (hD : 0 ≤ D)
    (S0 : Q 0 → Bool) (S1 : Q 1 → Bool) : 0 ≤ ktY P i0 i D S0 S1 :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun ω _ =>
    mul_nonneg (zv_nonneg (ktp_nonneg P i0 hD 0) _ _) (zv_nonneg (ktp_nonneg P i0 hD 1) _ _))

theorem hit_prob (P : Scheme (Fin 2) (Fin n) Ω Q A) (hp : P.Private) [Nonempty Ω]
    (i0 i : Fin n) {D : ℝ} (hD : 1 ≤ D)
    (hD2 : ((min (Fintype.card (Q 0)) (Fintype.card (Q 1)) : ℕ) : ℝ) ≤ D ^ 2) :
    1 / 4 ≤ ex2 (ktp P i0 D 0) (ktp P i0 D 1) (hitI P i) := by
  have hD0 : 0 < D := by linarith
  have h1 := ktY_mean P hp i0 i hD0
  have h2 := ktY_second P hp i0 i hD0 hD2
  set W : (Q 0 → Bool) × (Q 1 → Bool) → ℝ := fun S => wt (ktp P i0 D 0) S.1 *
    wt (ktp P i0 D 1) S.2 with hW
  have hW0 : ∀ S, 0 ≤ W S := fun S => mul_nonneg
    (wt_nonneg (ktp_nonneg P i0 hD0.le 0) (ktp_le_one P i0 D 0) _)
    (wt_nonneg (ktp_nonneg P i0 hD0.le 1) (ktp_le_one P i0 D 1) _)
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := univ)
    (r := fun S => W S * ktY P i0 i D S.1 S.2)
    (f := fun S => W S * ktY P i0 i D S.1 S.2 ^ 2) (g := fun S => W S * hitI P i S.1 S.2)
    (fun S _ => mul_nonneg (hW0 S) (sq_nonneg _))
    (fun S _ => mul_nonneg (hW0 S) (by unfold hitI; split_ifs <;> norm_num))
    (fun S _ => by
      unfold hitI
      split_ifs with h
      · apply le_of_eq; ring
      · rw [ktY_eq_zero P i0 i D S.1 S.2 h]; simp)
  have e1 : ∑ S, W S * ktY P i0 i D S.1 S.2 = 1 := h1
  have e2 : ∑ S, W S * ktY P i0 i D S.1 S.2 ^ 2 ≤ 2 + 2 / D := h2
  change (∑ S, W S * ktY P i0 i D S.1 S.2) ^ 2 ≤
    (∑ S, W S * ktY P i0 i D S.1 S.2 ^ 2) * ex2 (ktp P i0 D 0) (ktp P i0 D 1) (hitI P i) at hcs
  rw [e1, one_pow] at hcs
  have hE0 : 0 ≤ ex2 (ktp P i0 D 0) (ktp P i0 D 1) (hitI P i) :=
    Finset.sum_nonneg fun S _ => mul_nonneg (hW0 S) (by unfold hitI; split_ifs <;> norm_num)
  have h4 : 2 + 2 / D ≤ 4 := by
    have : 2 / D ≤ 2 := by rw [div_le_iff₀ hD0]; linarith
    linarith
  nlinarith

theorem ex2_left {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (p0 : α → ℝ) (p1 : β → ℝ) (f : (α → Bool) → ℝ) :
    ex2 p0 p1 (fun S0 _ => f S0) = ∑ S0, wt p0 S0 * f S0 := by
  have := ex2_sep p0 p1 (univ : Finset Unit) (fun _ S0 => f S0) (fun _ _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul,
    sum_wt] at this
  exact this

theorem ex2_right {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (p0 : α → ℝ) (p1 : β → ℝ) (g : (β → Bool) → ℝ) :
    ex2 p0 p1 (fun _ S1 => g S1) = ∑ S1, wt p1 S1 * g S1 := by
  have := ex2_sep p0 p1 (univ : Finset Unit) (fun _ _ => 1) (fun _ S1 => g S1)
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul,
    mul_one, sum_wt] at this
  exact this

theorem sum_ktp_le (P : Scheme (Fin 2) (Fin n) Ω Q A) [Nonempty Ω] (i0 : Fin n) {D : ℝ}
    (hD : 0 ≤ D) (s : Fin 2) : ∑ q, ktp P i0 D s q ≤ D := by
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  calc ∑ q, ktp P i0 D s q ≤ ∑ q, D * cnt P i0 s q / Fintype.card Ω :=
        Finset.sum_le_sum fun q _ => min_le_right _ _
    _ = D := by
        rw [← Finset.sum_div, ← Finset.mul_sum, sum_cnt]; field_simp

theorem kt_query_bound' [Nonempty Ω] (P : Scheme (Fin 2) (Fin n) Ω Q A) (hc : P.Correct)
    (hp : P.Private) :
    n ^ 2 ≤ 16 * (Nat.clog 2 (Fintype.card (A 0)) + Nat.clog 2 (Fintype.card (A 1))) ^ 2 *
      min (Fintype.card (Q 0)) (Fintype.card (Q 1)) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  set i0 : Fin n := ⟨0, hn⟩
  obtain ⟨ω0⟩ := ‹Nonempty Ω›
  set m := min (Fintype.card (Q 0)) (Fintype.card (Q 1)) with hm
  have hm1 : 1 ≤ m := by
    have h0 : 0 < Fintype.card (Q 0) := Fintype.card_pos_iff.mpr ⟨P.query i0 ω0 0⟩
    have h1 : 0 < Fintype.card (Q 1) := Fintype.card_pos_iff.mpr ⟨P.query i0 ω0 1⟩
    omega
  set D := Real.sqrt m with hDdef
  have hD1 : 1 ≤ D := by
    rw [hDdef, Real.one_le_sqrt]; exact_mod_cast hm1
  have hD2 : (m : ℝ) = D ^ 2 := by rw [hDdef, Real.sq_sqrt (Nat.cast_nonneg _)]
  set ℓ0 := Nat.clog 2 (Fintype.card (A 0))
  set ℓ1 := Nat.clog 2 (Fintype.card (A 1))
  have hp0 := ktp_nonneg P i0 (D := D) (by linarith) 0
  have hp0' := ktp_le_one P i0 D 0
  have hp1 := ktp_nonneg P i0 (D := D) (by linarith) 1
  have hp1' := ktp_le_one P i0 D 1
  -- sum over indices of the hit probabilities
  have hsum : (n : ℝ) / 4 ≤ ∑ i : Fin n, ex2 (ktp P i0 D 0) (ktp P i0 D 1) (hitI P i) := by
    calc (n : ℝ) / 4 = ∑ _i : Fin n, (1 / 4 : ℝ) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => hit_prob P hp i0 i hD1 (le_of_eq hD2)
  have hswap : ∑ i : Fin n, ex2 (ktp P i0 D 0) (ktp P i0 D 1) (hitI P i) =
      ex2 (ktp P i0 D 0) (ktp P i0 D 1) (fun S0 S1 => ∑ i, hitI P i S0 S1) := by
    unfold ex2; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ => by rw [Finset.mul_sum]
  have hcount : ∀ S0 S1, ∑ i, hitI P i S0 S1 ≤
      ℓ0 * ((univ.filter fun q => S0 q = true).card : ℝ) +
        ℓ1 * ((univ.filter fun q => S1 q = true).card : ℝ) := by
    intro S0 S1
    have := hitSet_card P hc (univ.filter fun q => S0 q = true) (univ.filter fun q => S1 q = true)
    unfold hitI
    rw [Finset.sum_boole]
    have : ((hitSet P (univ.filter fun q => S0 q = true)
        (univ.filter fun q => S1 q = true)).card : ℝ) ≤
        ((ℓ0 * (univ.filter fun q => S0 q = true).card +
          ℓ1 * (univ.filter fun q => S1 q = true).card : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    have e : (univ.filter fun x => x ∈ hitSet P (univ.filter fun q => S0 q = true)
        (univ.filter fun q => S1 q = true)) = hitSet P (univ.filter fun q => S0 q = true)
        (univ.filter fun q => S1 q = true) := by ext; simp
    rw [e]; exact this
  have hmono := ex2_mono hp0 hp0' hp1 hp1' hcount
  have hlin : ex2 (ktp P i0 D 0) (ktp P i0 D 1) (fun S0 S1 =>
      ℓ0 * ((univ.filter fun q => S0 q = true).card : ℝ) +
        ℓ1 * ((univ.filter fun q => S1 q = true).card : ℝ)) =
      ℓ0 * ∑ q, ktp P i0 D 0 q + ℓ1 * ∑ q, ktp P i0 D 1 q := by
    have hadd : ∀ (F G : (Q 0 → Bool) → (Q 1 → Bool) → ℝ),
        ex2 (ktp P i0 D 0) (ktp P i0 D 1) (fun S0 S1 => F S0 S1 + G S0 S1) =
        ex2 (ktp P i0 D 0) (ktp P i0 D 1) F + ex2 (ktp P i0 D 0) (ktp P i0 D 1) G := by
      intro F G; unfold ex2; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun S _ => by ring
    rw [hadd, ex2_left (f := fun S0 => ℓ0 * ((univ.filter fun q => S0 q = true).card : ℝ)),
      ex2_right (g := fun S1 => ℓ1 * ((univ.filter fun q => S1 q = true).card : ℝ))]
    rw [← sum_wt_card (ktp P i0 D 0), ← sum_wt_card (ktp P i0 D 1), Finset.mul_sum,
      Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hbits : ℓ0 * ∑ q, ktp P i0 D 0 q + ℓ1 * ∑ q, ktp P i0 D 1 q ≤ (ℓ0 + ℓ1) * D := by
    have a := sum_ktp_le P i0 (D := D) (by linarith) 0
    have b := sum_ktp_le P i0 (D := D) (by linarith) 1
    have : (0 : ℝ) ≤ ℓ0 := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ ℓ1 := Nat.cast_nonneg _
    nlinarith
  have hn4 : (n : ℝ) ≤ 4 * ((ℓ0 + ℓ1) * D) := by
    have := hsum.trans (hswap ▸ le_rfl) |>.trans (hmono.trans (hlin ▸ le_rfl)) |>.trans hbits
    linarith
  have hsq : (n : ℝ) ^ 2 ≤ 16 * ((ℓ0 : ℝ) + ℓ1) ^ 2 * m := by
    rw [hD2]
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    calc (n : ℝ) ^ 2 ≤ (4 * ((ℓ0 + ℓ1) * D)) ^ 2 := pow_le_pow_left₀ h0 hn4 2
      _ = 16 * ((ℓ0 : ℝ) + ℓ1) ^ 2 * D ^ 2 := by ring
  exact_mod_cast hsq

end CityITPIR

open CityITPIR

theorem solution {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω] {Q A : Fin 2 → Type}
    [∀ s, Fintype (Q s)] [∀ s, DecidableEq (Q s)] [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)]
    (P : Scheme (Fin 2) (Fin n) Ω Q A) (hc : P.Correct) (hp : P.Private) :
    n ^ 2 ≤ 16 * (Nat.clog 2 (Fintype.card (A 0)) + Nat.clog 2 (Fintype.card (A 1))) ^ 2 *
      min (Fintype.card (Q 0)) (Fintype.card (Q 1)) :=
  kt_query_bound' P hc hp
