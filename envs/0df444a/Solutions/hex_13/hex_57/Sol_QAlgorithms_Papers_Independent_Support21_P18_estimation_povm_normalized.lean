-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Support21.P18.estimation_povm_normalized
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:46:37.54299+00:00
-- url     : https://prove2.me/submissions/d3ed011f-0f0b-4dbd-955d-6be9ea621ab3

import Definitions.hex_13.hex_19.Def_QAlgorithms_Papers_Independent_Support21_P18

noncomputable section

open MeasureTheory Filter
open scoped ComplexConjugate Matrix ComplexOrder Matrix.Norms.L2Operator
open QAlgorithms QAlgorithms.Papers.Independent.Support21.P18

attribute [local instance] Classical.propDecidable
attribute [local instance] Classical.decEq

namespace P18H

abbrev E2 := EuclideanSpace ℂ (Fin 2)

instance haarProb2 : IsProbabilityMeasure (QAlgorithms.Schur.unitaryHaar 2) :=
  ⟨Measure.haarMeasure_self⟩

def g (U : Matrix.unitaryGroup (Fin 2) ℂ) : E2 :=
  act (U : Matrix (Fin 2) (Fin 2) ℂ) (ket (0 : Fin 2))

lemma g_cont : Continuous g := by
  unfold g; exact QuditFidelity.haarState_continuous 2 (by norm_num)

lemma pureLaw_eq : pureLaw = (QAlgorithms.Schur.unitaryHaar 2).map g := rfl

instance : IsProbabilityMeasure pureLaw := by
  rw [pureLaw_eq]; exact Measure.isProbabilityMeasure_map g_cont.measurable.aemeasurable

lemma g_state (U : Matrix.unitaryGroup (Fin 2) ℂ) : ‖g U‖ = 1 := by
  rw [g, act_norm_of_mem_unitaryGroup U.property]; simp [ket]

lemma integral_pureLaw {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E2 → F) (hf : Continuous f) :
    ∫ φ, f φ ∂pureLaw = ∫ U, f (g U) ∂(QAlgorithms.Schur.unitaryHaar 2) := by
  rw [pureLaw_eq, integral_map g_cont.measurable.aemeasurable hf.aestronglyMeasurable]

lemma act_act (A B : Matrix (Fin 2) (Fin 2) ℂ) (v : E2) : act A (act B v) = act (A * B) v := by
  simp only [act, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

instance : (QAlgorithms.Schur.unitaryHaar 2).IsMulLeftInvariant := by
  unfold QAlgorithms.Schur.unitaryHaar; infer_instance

lemma invariant {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : Matrix.unitaryGroup (Fin 2) ℂ) (f : E2 → F) (hf : Continuous f) :
    ∫ φ, f (act (V : Matrix (Fin 2) (Fin 2) ℂ) φ) ∂pureLaw = ∫ φ, f φ ∂pureLaw := by
  have hc : Continuous (fun φ : E2 => f (act (V : Matrix (Fin 2) (Fin 2) ℂ) φ)) := by
    apply hf.comp; unfold act; fun_prop
  rw [integral_pureLaw _ hc, integral_pureLaw _ hf]
  have := integral_mul_left_eq_self (μ := QAlgorithms.Schur.unitaryHaar 2) (fun U => f (g U)) V
  rw [← this]
  congr 1; ext U
  simp [g, act_act]

lemma integrable_pureLaw {F : Type*} [NormedAddCommGroup F] (f : E2 → F) (hf : Continuous f) :
    Integrable f pureLaw := by
  rw [pureLaw_eq]
  apply (integrable_map_measure hf.aestronglyMeasurable g_cont.measurable.aemeasurable).mpr
  exact (hf.comp g_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)


lemma sk_apply (N : ℕ) (ψ : E2) (k : Fin (N + 1)) :
    symmetricQubitKet N ψ k = (Real.sqrt (Nat.choose N k.val : ℝ) : ℂ) * ψ 0 ^ (N - k.val) * ψ 1 ^ k.val := rfl

lemma inner2 (φ ψ : E2) : inner ℂ φ ψ = conj (φ 0) * ψ 0 + conj (φ 1) * ψ 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma sk_inner (N : ℕ) (φ ψ : E2) :
    inner ℂ (symmetricQubitKet N φ) (symmetricQubitKet N ψ) = inner ℂ φ ψ ^ N := by
  rw [inner2]
  conv_rhs => rw [add_comm, add_pow, Finset.sum_range]
  simp only [PiLp.inner_apply, sk_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : (Real.sqrt (Nat.choose N k.val : ℝ) : ℂ) * (Real.sqrt (Nat.choose N k.val : ℝ) : ℂ)
      = (Nat.choose N k.val : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp
  simp only [RCLike.inner_apply, map_mul, map_pow, Complex.conj_ofReal]
  rw [mul_pow, mul_pow]
  linear_combination (conj (φ 0) ^ (N - k.val) * conj (φ 1) ^ k.val * ψ 0 ^ (N - k.val) * ψ 1 ^ k.val) * hs


lemma sk_cont (N : ℕ) (k : Fin (N + 1)) : Continuous (fun φ : E2 => symmetricQubitKet N φ k) := by
  simp only [sk_apply]; fun_prop

def fkl (N : ℕ) (k l : Fin (N + 1)) (φ : E2) : ℂ :=
  symmetricQubitKet N φ k * conj (symmetricQubitKet N φ l)

lemma fkl_cont (N : ℕ) (k l : Fin (N + 1)) : Continuous (fkl N k l) := by
  unfold fkl; have := sk_cont N k; have := sk_cont N l; fun_prop

def phaseU (ω : ℂ) (h : ‖ω‖ = 1) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![1, ω], by
    have hω : ω * conj ω = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; simp
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, hω]⟩

lemma act_phase (ω : ℂ) (h : ‖ω‖ = 1) (φ : E2) :
    (act ((phaseU ω h : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) φ) 0 = φ 0 ∧
    (act ((phaseU ω h : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) φ) 1 = ω * φ 1 := by
  simp [phaseU, act]

lemma sk_phase (N : ℕ) (ω : ℂ) (h : ‖ω‖ = 1) (φ : E2) (k : Fin (N + 1)) :
    symmetricQubitKet N (act ((phaseU ω h : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) φ) k
      = ω ^ k.val * symmetricQubitKet N φ k := by
  rw [sk_apply, sk_apply, (act_phase ω h φ).1, (act_phase ω h φ).2]; ring

lemma offdiag (N : ℕ) (k l : Fin (N + 1)) (hkl : k ≠ l) :
    ∫ φ, fkl N k l φ ∂pureLaw = 0 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N + 1 : ℕ))
  have hprim : IsPrimitiveRoot ω (N + 1) := Complex.isPrimitiveRoot_exp (N + 1) (by omega)
  have hn : ‖ω‖ = 1 := hprim.norm'_eq_one (by omega)
  have hω : ω * conj ω = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  have hinv := invariant (phaseU ω hn) (fkl N k l) (fkl_cont N k l)
  have hpt : ∀ φ, fkl N k l (act ((phaseU ω hn : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) φ)
      = (ω ^ k.val * conj ω ^ l.val) * fkl N k l φ := by
    intro φ; simp only [fkl, sk_phase, map_mul, map_pow]; ring
  simp_rw [hpt] at hinv
  rw [integral_const_mul] at hinv
  set I := ∫ φ, fkl N k l φ ∂pureLaw
  have hne : ω ^ l.val ≠ ω ^ k.val := by
    intro he
    exact hkl (Fin.ext (hprim.pow_inj k.isLt l.isLt he.symm))
  have h2 : (ω ^ l.val - ω ^ k.val) * I = 0 := by
    have : ω ^ l.val * conj ω ^ l.val = 1 := by rw [← mul_pow, hω, one_pow]
    linear_combination (-(ω ^ l.val)) * hinv + (ω ^ k.val * I) * this
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · exact h


def ak (N : ℕ) (k : Fin (N + 1)) : ℝ := ∫ φ, ‖symmetricQubitKet N φ k‖ ^ 2 ∂pureLaw

lemma ofReal_normsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma fkk (N : ℕ) (k : Fin (N + 1)) (φ : E2) :
    fkl N k k φ = ((‖symmetricQubitKet N φ k‖ ^ 2 : ℝ) : ℂ) := by
  rw [ofReal_normsq]; rfl

lemma quad (N : ℕ) (ψ : E2) :
    ∫ φ, ‖inner ℂ (symmetricQubitKet N ψ) (symmetricQubitKet N φ)‖ ^ 2 ∂pureLaw =
      ∑ k, ‖symmetricQubitKet N ψ k‖ ^ 2 * ak N k := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hz : ∀ φ, ((‖inner ℂ (symmetricQubitKet N ψ) (symmetricQubitKet N φ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ k, ∑ l, (conj (symmetricQubitKet N ψ k) * symmetricQubitKet N ψ l) * fkl N k l φ := by
    intro φ
    rw [ofReal_normsq, PiLp.inner_apply, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [RCLike.inner_apply, fkl, map_mul, Complex.conj_conj]; ring
  simp_rw [hz]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ =>
    (integrable_pureLaw _ (fkl_cont N k l)).const_mul _))]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ (fun l _ => (integrable_pureLaw _ (fkl_cont N k l)).const_mul _)]
  rw [Finset.sum_eq_single k]
  · rw [integral_const_mul]
    simp_rw [fkk]
    rw [integral_complex_ofReal, ak]
    have := ofReal_normsq (symmetricQubitKet N ψ k)
    push_cast at this; rw [this]; ring
  · intro l _ hl
    rw [integral_const_mul, offdiag N k l (Ne.symm hl), mul_zero]
  · simp

def rotU (ψ : E2) (h : ‖ψ‖ = 1) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![conj (ψ 0), conj (ψ 1); -ψ 1, ψ 0], by
    have h2 : ‖ψ‖ ^ 2 = 1 := by rw [h]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
    have hc : ψ 0 * conj (ψ 0) + ψ 1 * conj (ψ 1) = 1 := by
      rw [← ofReal_normsq, ← ofReal_normsq, ← Complex.ofReal_add, h2, Complex.ofReal_one]
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
    · linear_combination hc
    · ring
    · ring
    · linear_combination hc⟩

lemma act_rot (ψ : E2) (h : ‖ψ‖ = 1) (φ : E2) :
    (act ((rotU ψ h : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) φ) 0 = inner ℂ ψ φ := by
  rw [inner2]; simp [rotU, act, dotProduct, Fin.sum_univ_two]

lemma rot_const (N : ℕ) (ψ : E2) (h : ‖ψ‖ = 1) :
    ∫ φ, ‖inner ℂ ψ φ‖ ^ (2 * N) ∂pureLaw = ∫ φ, ‖φ 0‖ ^ (2 * N) ∂pureLaw := by
  have hc : Continuous (fun φ : E2 => ‖φ 0‖ ^ (2 * N)) := by fun_prop
  have := invariant (rotU ψ h) (fun φ : E2 => ‖φ 0‖ ^ (2 * N)) hc
  simp only [act_rot] at this
  exact this

lemma key (N : ℕ) (ψ : E2) (h : ‖ψ‖ = 1) :
    ∑ k, ‖symmetricQubitKet N ψ k‖ ^ 2 * ak N k = ak N 0 := by
  rw [← quad]
  have e1 : ∀ φ : E2, ‖inner ℂ (symmetricQubitKet N ψ) (symmetricQubitKet N φ)‖ ^ 2
      = ‖inner ℂ ψ φ‖ ^ (2 * N) := by
    intro φ; rw [sk_inner, norm_pow, ← pow_mul, mul_comm]
  simp_rw [e1]
  rw [rot_const N ψ h, ak]
  congr 1; ext φ
  rw [sk_apply]; simp [norm_pow, ← pow_mul, mul_comm]


lemma sk_norm_sq (N : ℕ) (ψ : E2) (k : Fin (N + 1)) :
    ‖symmetricQubitKet N ψ k‖ ^ 2 =
      (Nat.choose N k.val : ℝ) * (‖ψ 0‖ ^ 2) ^ (N - k.val) * (‖ψ 1‖ ^ 2) ^ k.val := by
  rw [sk_apply, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (N - k.val), mul_comm k.val]

lemma sk_norm (N : ℕ) (φ : E2) : ‖symmetricQubitKet N φ‖ ^ 2 = (‖φ‖ ^ 2) ^ N := by
  have h := sk_inner N φ φ
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have : ((‖symmetricQubitKet N φ‖ ^ 2 : ℝ) : ℂ) = (((‖φ‖ ^ 2) ^ N : ℝ) : ℂ) := by
    push_cast; exact h
  exact_mod_cast this

lemma trace_ak (N : ℕ) : ∑ k, ak N k = 1 := by
  unfold ak
  rw [← integral_finsetSum _ (fun k _ => integrable_pureLaw (fun φ : E2 => ‖symmetricQubitKet N φ k‖ ^ 2)
    (by have := sk_cont N k; fun_prop))]
  have e : ∀ φ : E2, ∑ k, ‖symmetricQubitKet N φ k‖ ^ 2 = (‖φ‖ ^ 2) ^ N := by
    intro φ; rw [← sk_norm, EuclideanSpace.norm_sq_eq]
  simp_rw [e]
  rw [integral_pureLaw _ (by fun_prop)]
  simp [g_state]

lemma ak_const (N : ℕ) (k : Fin (N + 1)) : ak N k = ak N 0 := by
  set Q : Polynomial ℝ := ∑ j : Fin (N + 1),
    Polynomial.monomial j.val ((Nat.choose N j.val : ℝ) * (ak N j - ak N 0))
  have hroot : ∀ x : ℝ, 0 ≤ x → Q.eval x = 0 := by
    intro x hx
    set r : ℝ := (Real.sqrt (1 + x))⁻¹
    have hr2 : r ^ 2 * (1 + x) = 1 := by
      simp only [r, inv_pow, Real.sq_sqrt (by linarith : (0:ℝ) ≤ 1 + x)]
      field_simp
    set ψ : E2 := WithLp.toLp 2 ![(r : ℂ), (r * Real.sqrt x : ℝ)]
    have h0 : ‖ψ 0‖ ^ 2 = r ^ 2 := by simp [ψ, Complex.norm_real]
    have h1 : ‖ψ 1‖ ^ 2 = r ^ 2 * x := by
      simp [ψ, Complex.norm_real, mul_pow, Real.sq_sqrt hx]
    have hn : ‖ψ‖ = 1 := by
      have : ‖ψ‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0, h1]; linarith
      have hn0 : 0 ≤ ‖ψ‖ := norm_nonneg _
      nlinarith
    have hsq : ∀ j : Fin (N + 1), ‖symmetricQubitKet N ψ j‖ ^ 2 =
        (r ^ 2) ^ N * ((Nat.choose N j.val : ℝ) * x ^ j.val) := by
      intro j
      rw [sk_norm_sq, h0, h1, mul_pow, mul_comm ((r ^ 2) ^ j.val)]
      have : (r ^ 2) ^ N = (r ^ 2) ^ (N - j.val) * (r ^ 2) ^ j.val := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp j.isLt)]
      rw [this]; ring
    have hk := key N ψ hn
    have hs : ∑ j : Fin (N + 1), ‖symmetricQubitKet N ψ j‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, sk_norm, hn]; simp
    have hr0 : (r ^ 2) ^ N ≠ 0 := by
      apply pow_ne_zero; intro h; rw [h] at hr2; simp at hr2
    have : (r ^ 2) ^ N * Q.eval x = 0 := by
      simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.mul_sum]
      have : ∑ j : Fin (N + 1), ‖symmetricQubitKet N ψ j‖ ^ 2 * (ak N j - ak N 0) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, hk, ← Finset.sum_mul, hs]; ring
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsq]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hr0
    · exact h
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono _ (Set.Ici_infinite (0 : ℝ))
    intro x hx; exact hroot x hx
  have hc := congrArg (fun p => Polynomial.coeff p k.val) hQ
  simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single k (fun j _ hj => by rw [if_neg (fun h => hj (Fin.ext h))])
    (by simp)] at hc
  simp only [if_true] at hc
  have hC : (Nat.choose N k.val : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt)).ne'
  have := (mul_eq_zero.mp hc).resolve_left hC
  linarith

lemma ak_val (N : ℕ) (k : Fin (N + 1)) : ak N k = 1 / ((N : ℝ) + 1) := by
  have h := trace_ak N
  simp_rw [ak_const N] at h
  rw [ak_const N k]
  simp at h
  field_simp; linarith


lemma effect_cont (N : ℕ) : Continuous (estimationEffect N) := by
  have h : Continuous (fun phi : E2 => (Matrix.of fun a b =>
        (symmetricQubitKet N phi) a * conj ((symmetricQubitKet N phi) b) :
          Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) := by
    apply continuous_pi; intro k; apply continuous_pi; intro l
    have := sk_cont N k; have := sk_cont N l
    simp only [Matrix.of_apply]; fun_prop
  exact h.const_smul ((N + 1 : ℕ) : ℂ)

def entryCLM {n : Type*} [Fintype n] [DecidableEq n] (k l : n) : Matrix n n ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A k l, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

lemma effect_integral (N : ℕ) : ∫ φ, estimationEffect N φ ∂pureLaw = 1 := by
  ext k l
  have hi := integrable_pureLaw _ (effect_cont N)
  have := (entryCLM k l).integral_comp_comm hi
  change _ = (∫ φ, estimationEffect N φ ∂pureLaw) k l at this
  rw [← this]
  change ∫ φ, estimationEffect N φ k l ∂pureLaw = _
  have e : ∀ φ, estimationEffect N φ k l = ((N + 1 : ℕ) : ℂ) * fkl N k l φ := by
    intro φ; rfl
  simp_rw [e]
  rw [integral_const_mul]
  by_cases hkl : k = l
  · subst hkl
    simp_rw [fkk]
    rw [integral_complex_ofReal]
    change _ * ((ak N k : ℝ) : ℂ) = _
    rw [ak_val]; simp
    field_simp
  · rw [offdiag N k l hkl, Matrix.one_apply_ne hkl, mul_zero]


lemma trace_pd_pd {n : Type*} [Fintype n] (a b : EuclideanSpace ℂ n) :
    (pureDensity a * pureDensity b).trace = ((‖inner ℂ a b‖ ^ 2 : ℝ) : ℂ) := by
  rw [ofReal_normsq, PiLp.inner_apply, map_sum, Finset.sum_mul_sum]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureDensity, Matrix.of_apply,
    RCLike.inner_apply, map_mul, Complex.conj_conj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma effect_psd (N : ℕ) (φ : E2) : (estimationEffect N φ).PosSemidef := by
  unfold estimationEffect
  exact (Matrix.posSemidef_vecMulVec_self_star (WithLp.ofLp (symmetricQubitKet N φ))).smul
    (Nat.cast_nonneg _)

local instance matMeas (I : Type*) [Fintype I] : MeasurableSpace (Matrix I I ℂ) := borel _
local instance matBorel (I : Type*) [Fintype I] : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩

def thePOVM (N : ℕ) : Measurements.DensityPOVM (SymmetricBasis N) (EuclideanSpace ℂ (Fin 2)) where
  reference := pureLaw
  finite := inferInstance
  density := estimationEffect N
  measurable := (effect_cont N).measurable
  positive := effect_psd N
  integrable := integrable_pureLaw _ (effect_cont N)
  complete := effect_integral N

lemma weight_eq (N : ℕ) (rho : Matrix (SymmetricBasis N) (SymmetricBasis N) ℂ) (φ : E2) :
    (estimationWeight N rho φ).re = effectProb (estimationEffect N φ) rho := rfl

lemma weight_cont (N : ℕ) (rho : Matrix (SymmetricBasis N) (SymmetricBasis N) ℂ) :
    Continuous (fun φ => (estimationWeight N rho φ).re) := by
  simp_rw [weight_eq]
  exact (Measurements.bornFunctional rho).continuous.comp (effect_cont N)

lemma weight_integral (N : ℕ) (rho : Matrix (SymmetricBasis N) (SymmetricBasis N) ℂ)
    (B : Set E2) :
    ∫ φ in B, (estimationWeight N rho φ).re ∂pureLaw =
      effectProb (∫ φ in B, estimationEffect N φ ∂pureLaw) rho := by
  simp_rw [weight_eq]
  exact (Measurements.bornFunctional rho).integral_comp_comm
    (integrable_pureLaw _ (effect_cont N)).integrableOn

end P18H

open P18H in
theorem solution (N : ℕ) (hN : 1 ≤ N) :
    (∃ P : Measurements.DensityPOVM (SymmetricBasis N) (EuclideanSpace ℂ (Fin 2)),
      P.reference = pureLaw ∧ P.density = estimationEffect N ∧
      ∀ (rho : Matrix (SymmetricBasis N) (SymmetricBasis N) ℂ) (hrho : IsDensityMatrix rho),
        Measurements.bornLaw (Measurements.densityOperatorPOVM P) rho hrho =
          estimationLaw N rho) ∧
    Integrable (estimationEffect N) pureLaw ∧
    (∀ phi : EuclideanSpace ℂ (Fin 2), (estimationEffect N phi).PosSemidef) ∧
    (∫ phi, estimationEffect N phi ∂pureLaw) = 1 ∧
    (∀ rho : Matrix (SymmetricBasis N) (SymmetricBasis N) ℂ, IsDensityMatrix rho →
      Integrable (fun phi => (estimationWeight N rho phi).re) pureLaw ∧
      (∀ phi, 0 ≤ (estimationWeight N rho phi).re) ∧
      (∫ phi, (estimationWeight N rho phi).re ∂pureLaw) = 1 ∧
      estimationLaw N rho Set.univ = 1) ∧
    (∀ phi psi : EuclideanSpace ℂ (Fin 2), IsState phi → IsState psi →
      (estimationWeight N (pureDensity (symmetricQubitKet N psi)) phi).re =
        ((N : ℝ) + 1) * ‖inner ℂ phi psi‖ ^ (2 * N)) := by
  have hnn : ∀ rho : Matrix (SymmetricBasis N) (SymmetricBasis N) ℂ, IsDensityMatrix rho →
      ∀ phi, 0 ≤ (estimationWeight N rho phi).re := fun rho hrho phi => by
    rw [weight_eq]; exact Measurements.born_nonnegative (effect_psd N phi) hrho.1
  have htot : ∀ rho : Matrix (SymmetricBasis N) (SymmetricBasis N) ℂ, IsDensityMatrix rho →
      (∫ phi, (estimationWeight N rho phi).re ∂pureLaw) = 1 := fun rho hrho => by
    have := weight_integral N rho Set.univ
    simp only [Measure.restrict_univ] at this
    rw [this, effect_integral]; simp [effectProb, hrho.2]
  refine ⟨⟨thePOVM N, rfl, rfl, fun rho hrho => ?_⟩, integrable_pureLaw _ (effect_cont N),
    effect_psd N, effect_integral N, fun rho hrho => ⟨integrable_pureLaw _ (weight_cont N rho),
    hnn rho hrho, htot rho hrho, ?_⟩, fun phi psi _ _ => ?_⟩
  · ext B hB
    rw [Measurements.bornLaw_apply _ _ _ B hB, estimationLaw, withDensity_apply _ hB,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_pureLaw _ (weight_cont N rho)).integrableOn
        (Filter.Eventually.of_forall (hnn rho hrho)), weight_integral]
    rfl
  · rw [estimationLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_pureLaw _ (weight_cont N rho))
        (Filter.Eventually.of_forall (hnn rho hrho)), htot rho hrho, ENNReal.ofReal_one]
  · rw [estimationWeight, estimationEffect, Matrix.smul_mul, Matrix.trace_smul, trace_pd_pd,
      sk_inner, norm_pow, ← pow_mul, mul_comm 2 N, smul_eq_mul]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]; push_cast; ring
