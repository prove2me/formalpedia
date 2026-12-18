-- Prove2me | solution 1 for OptGaussTomo.fuchs_van_de_graaf
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:33:33.076799+00:00
-- url     : https://prove2.me/submissions/f662e421-7545-42c4-b4fc-c227726aa895

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_b1.hex_45.Def_OptGaussTomo_purifiedDist
import Theorems.hex_e3.hex_18.Thm_BosonicLearn_traceDist_le_one

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false

open QAlgorithms.Papers.Independent.Dependency50.P33 (State traceSize NuclearExpansion)
open QAlgorithms.RealRegisters (Hilbert)
open OptGaussTomo
open scoped ENNReal

namespace FvdGAux

variable {I : Type}

lemma sq_summable (e : Hilbert I) : Summable (fun i => ‖(e : I → ℂ) i‖ ^ 2) := by
  have h := (lp.memℓp e)
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at h
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h

lemma norm_sq_eq (e : Hilbert I) : ‖e‖ ^ 2 = ∑' i, ‖(e : I → ℂ) i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) e
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h

lemma slice_mem (e : Hilbert (I × ℕ)) (k : ℕ) : Memℓp (fun i => (e : I × ℕ → ℂ) (i, k)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have h := sq_summable e
  have h2 : Summable ((fun p : I × ℕ => ‖(e : I × ℕ → ℂ) p‖ ^ 2) ∘ (fun i => (i, k))) :=
    h.comp_injective (fun a b hab => by simpa using hab)
  have h3 : Summable (fun i => ‖(e : I × ℕ → ℂ) (i, k)‖ ^ 2) := h2
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h3

noncomputable def slice (e : Hilbert (I × ℕ)) (k : ℕ) : Hilbert I := ⟨fun i => (e : I × ℕ → ℂ) (i, k), slice_mem e k⟩

@[simp] lemma slice_apply (e : Hilbert (I × ℕ)) (k : ℕ) (i : I) : (slice e k : I → ℂ) i = (e : I × ℕ → ℂ) (i, k) := rfl

lemma slice_norm_sq (e : Hilbert (I × ℕ)) (k : ℕ) : ‖slice e k‖ ^ 2 = ∑' i, ‖(e : I × ℕ → ℂ) (i, k)‖ ^ 2 := by
  rw [norm_sq_eq]; rfl

lemma hasSum_slice_norm_sq (e : Hilbert (I × ℕ)) : HasSum (fun k => ‖slice e k‖ ^ 2) (‖e‖ ^ 2) := by
  have h := (sq_summable e).hasSum
  rw [← norm_sq_eq] at h
  have h' : HasSum (fun p : ℕ × I => ‖(e : I × ℕ → ℂ) (p.2, p.1)‖ ^ 2) (‖e‖ ^ 2) := by
    have := (Equiv.prodComm ℕ I).hasSum_iff.mpr h
    exact this
  refine h'.prod_fiberwise (fun k => ?_)
  rw [slice_norm_sq]
  exact ((sq_summable (slice e k)).hasSum)

lemma fiber_sq_summable (e : Hilbert (I × ℕ)) (i : I) : Summable (fun k => ‖(e : I × ℕ → ℂ) (i, k)‖ ^ 2) :=
  (sq_summable e).comp_injective (fun a b h => by simpa using h)

lemma prod_summable (a b : Hilbert (I × ℕ)) (i j : I) :
    Summable (fun k => (a : I × ℕ → ℂ) (i, k) * star ((b : I × ℕ → ℂ) (j, k))) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    ((fiber_sq_summable a i).add (fiber_sq_summable b j))
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖(a : I × ℕ → ℂ) (i, k)‖ - ‖(b : I × ℕ → ℂ) (j, k)‖),
    norm_nonneg ((a : I × ℕ → ℂ) (i, k)), norm_nonneg ((b : I × ℕ → ℂ) (j, k))]

lemma slice_summable (e : Hilbert (I × ℕ)) : Summable (fun k => ‖slice e k‖ ^ 2) :=
  (hasSum_slice_norm_sq e).summable

lemma pair_summable (a b : Hilbert (I × ℕ)) : Summable (fun k => ‖slice a k‖ * ‖slice b k‖) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((slice_summable a).add (slice_summable b))
  nlinarith [sq_nonneg (‖slice a k‖ - ‖slice b k‖), norm_nonneg (slice a k), norm_nonneg (slice b k)]

lemma pair_le (a b : Hilbert (I × ℕ)) : ∑' k, ‖slice a k‖ * ‖slice b k‖ ≤ ‖a‖ * ‖b‖ := by
  have ha := hasSum_slice_norm_sq a
  have hb := hasSum_slice_norm_sq b
  refine tsum_le_of_sum_le' (by positivity) (fun F => ?_)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt F (fun k => ‖slice a k‖) (fun k => ‖slice b k‖)
  have h1 : ∑ k ∈ F, ‖slice a k‖ ^ 2 ≤ ‖a‖ ^ 2 :=
    sum_le_hasSum F (fun k _ => by positivity) ha
  have h2 : ∑ k ∈ F, ‖slice b k‖ ^ 2 ≤ ‖b‖ ^ 2 :=
    sum_le_hasSum F (fun k _ => by positivity) hb
  calc ∑ k ∈ F, ‖slice a k‖ * ‖slice b k‖
      ≤ Real.sqrt (∑ k ∈ F, ‖slice a k‖ ^ 2) * Real.sqrt (∑ k ∈ F, ‖slice b k‖ ^ 2) := hcs
    _ ≤ Real.sqrt (‖a‖ ^ 2) * Real.sqrt (‖b‖ ^ 2) := by
        gcongr
    _ = ‖a‖ * ‖b‖ := by rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

noncomputable def expL (u v : Hilbert (I × ℕ)) (n : ℕ) : Hilbert I :=
  if n % 2 = 0 then (1 / 2 : ℂ) • slice (u - v) (n / 2) else (1 / 2 : ℂ) • slice (u + v) (n / 2)

noncomputable def expR (u v : Hilbert (I × ℕ)) (n : ℕ) : Hilbert I :=
  if n % 2 = 0 then slice (u + v) (n / 2) else slice (u - v) (n / 2)

lemma even_idx (k : ℕ) : (2 * k) % 2 = 0 ∧ (2 * k) / 2 = k := by omega
lemma odd_idx (k : ℕ) : ¬ (2 * k + 1) % 2 = 0 ∧ (2 * k + 1) / 2 = k := by omega

lemma expL_even (u v : Hilbert (I × ℕ)) (k : ℕ) : expL u v (2 * k) = (1 / 2 : ℂ) • slice (u - v) k := by
  unfold expL; rw [if_pos (even_idx k).1, (even_idx k).2]
lemma expL_odd (u v : Hilbert (I × ℕ)) (k : ℕ) : expL u v (2 * k + 1) = (1 / 2 : ℂ) • slice (u + v) k := by
  unfold expL; rw [if_neg (odd_idx k).1, (odd_idx k).2]
lemma expR_even (u v : Hilbert (I × ℕ)) (k : ℕ) : expR u v (2 * k) = slice (u + v) k := by
  unfold expR; rw [if_pos (even_idx k).1, (even_idx k).2]
lemma expR_odd (u v : Hilbert (I × ℕ)) (k : ℕ) : expR u v (2 * k + 1) = slice (u - v) k := by
  unfold expR; rw [if_neg (odd_idx k).1, (odd_idx k).2]

lemma exp_norm_even (u v : Hilbert (I × ℕ)) (k : ℕ) :
    ‖expL u v (2 * k)‖ * ‖expR u v (2 * k)‖ = (1 / 2) * (‖slice (u - v) k‖ * ‖slice (u + v) k‖) := by
  rw [expL_even, expR_even, norm_smul]; norm_num; ring
lemma exp_norm_odd (u v : Hilbert (I × ℕ)) (k : ℕ) :
    ‖expL u v (2 * k + 1)‖ * ‖expR u v (2 * k + 1)‖ = (1 / 2) * (‖slice (u - v) k‖ * ‖slice (u + v) k‖) := by
  rw [expL_odd, expR_odd, norm_smul]; norm_num; ring

lemma exp_summable (u v : Hilbert (I × ℕ)) : Summable (fun n => ‖expL u v n‖ * ‖expR u v n‖) := by
  apply Summable.even_add_odd
  · simp_rw [exp_norm_even]; exact (pair_summable (u - v) (u + v)).mul_left _
  · simp_rw [exp_norm_odd]; exact (pair_summable (u - v) (u + v)).mul_left _

lemma exp_tsum (u v : Hilbert (I × ℕ)) :
    ∑' n, ‖expL u v n‖ * ‖expR u v n‖ = ∑' k, ‖slice (u - v) k‖ * ‖slice (u + v) k‖ := by
  rw [← tsum_even_add_odd]
  · simp_rw [exp_norm_even, exp_norm_odd]
    rw [tsum_mul_left, ← two_mul, ← mul_assoc]; norm_num
  · simp_rw [exp_norm_even]; exact (pair_summable (u - v) (u + v)).mul_left _
  · simp_rw [exp_norm_odd]; exact (pair_summable (u - v) (u + v)).mul_left _

lemma exp_coeff (ρ σ : Matrix I I ℂ) (u v : Hilbert (I × ℕ)) (hu : Purifies ρ u) (hv : Purifies σ v) (i j : I) :
    (ρ - σ) i j = ∑' n, (expL u v n : I → ℂ) i * star ((expR u v n : I → ℂ) j) := by
  set U := (u : I × ℕ → ℂ)
  set V := (v : I × ℕ → ℂ)
  have e1 : ∀ k, (expL u v (2 * k) : I → ℂ) i * star ((expR u v (2 * k) : I → ℂ) j) =
      (1 / 2 : ℂ) * (U (i, k) * star (U (j, k)) + U (i, k) * star (V (j, k)) -
        V (i, k) * star (U (j, k)) - V (i, k) * star (V (j, k))) := by
    intro k
    rw [expL_even, expR_even]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, slice_apply, lp.coeFn_sub, lp.coeFn_add,
      Pi.sub_apply, Pi.add_apply, star_add, U, V]
    ring
  have e2 : ∀ k, (expL u v (2 * k + 1) : I → ℂ) i * star ((expR u v (2 * k + 1) : I → ℂ) j) =
      (1 / 2 : ℂ) * (U (i, k) * star (U (j, k)) - U (i, k) * star (V (j, k)) +
        V (i, k) * star (U (j, k)) - V (i, k) * star (V (j, k))) := by
    intro k
    rw [expL_odd, expR_odd]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, slice_apply, lp.coeFn_sub, lp.coeFn_add,
      Pi.sub_apply, Pi.add_apply, star_sub, U, V]
    ring
  have s1 := prod_summable u u i j
  have s2 := prod_summable u v i j
  have s3 := prod_summable v u i j
  have s4 := prod_summable v v i j
  have hs1 : Summable (fun k => (expL u v (2 * k) : I → ℂ) i * star ((expR u v (2 * k) : I → ℂ) j)) := by
    simp_rw [e1]; exact (((s1.add s2).sub s3).sub s4).mul_left _
  have hs2 : Summable (fun k => (expL u v (2 * k + 1) : I → ℂ) i * star ((expR u v (2 * k + 1) : I → ℂ) j)) := by
    simp_rw [e2]; exact (((s1.sub s2).add s3).sub s4).mul_left _
  rw [← tsum_even_add_odd (f := fun n => (expL u v n : I → ℂ) i * star ((expR u v n : I → ℂ) j)) hs1 hs2,
    ← hs1.tsum_add hs2]
  have hsum : ∀ k, (expL u v (2 * k) : I → ℂ) i * star ((expR u v (2 * k) : I → ℂ) j) +
      (expL u v (2 * k + 1) : I → ℂ) i * star ((expR u v (2 * k + 1) : I → ℂ) j) =
      U (i, k) * star (U (j, k)) - V (i, k) * star (V (j, k)) := by
    intro k; rw [e1, e2]; ring
  simp_rw [hsum]
  rw [s1.tsum_sub s4, Matrix.sub_apply, hu i j, hv i j]

noncomputable def nucExp (ρ σ : Matrix I I ℂ) (u v : Hilbert (I × ℕ)) (hu : Purifies ρ u) (hv : Purifies σ v) :
    NuclearExpansion (ρ - σ) where
  left := expL u v
  right := expR u v
  summable := exp_summable u v
  coefficients := exp_coeff ρ σ u v hu hv

lemma traceSize_le (ρ σ : Matrix I I ℂ) (u v : Hilbert (I × ℕ)) (hu : Purifies ρ u) (hv : Purifies σ v) :
    traceSize (ρ - σ) ≤ ENNReal.ofReal (‖u - v‖ * ‖u + v‖) := by
  refine (iInf_le _ (nucExp ρ σ u v hu hv)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  show ∑' n, ‖expL u v n‖ * ‖expR u v n‖ ≤ ‖u - v‖ * ‖u + v‖
  rw [exp_tsum]
  exact pair_le (u - v) (u + v)

end FvdGAux

namespace FvdGAux

variable {I : Type}

lemma key_bound (ρ σ : Matrix I I ℂ) (u v : Hilbert (I × ℕ)) (hu1 : ‖u‖ = 1) (hv1 : ‖v‖ = 1)
    (hu : Purifies ρ u) (hv : Purifies σ v) :
    (BosonicLearn.traceDist ρ σ).toReal ≤ Real.sqrt (1 - ‖inner ℂ u v‖ ^ 2) := by
  set z : ℂ := inner ℂ u v with hz
  set c : ℂ := if z = 0 then 1 else star z / (‖z‖ : ℂ) with hc
  have hcn : ‖c‖ = 1 := by
    rw [hc]; split_ifs with h
    · simp
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
  have hcc : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hcn]; norm_num
  set v' : Hilbert (I × ℕ) := c • v with hv'
  have hv'1 : ‖v'‖ = 1 := by rw [hv', norm_smul, hcn, hv1, one_mul]
  have hv'p : Purifies σ v' := by
    intro i j
    rw [hv i j]
    congr 1
    funext k
    simp only [hv', lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, star_mul']
    calc (v : I × ℕ → ℂ) (i, k) * star ((v : I × ℕ → ℂ) (j, k))
        = (c * star c) * ((v : I × ℕ → ℂ) (i, k) * star ((v : I × ℕ → ℂ) (j, k))) := by rw [hcc, one_mul]
      _ = c * (v : I × ℕ → ℂ) (i, k) * (star c * star ((v : I × ℕ → ℂ) (j, k))) := by ring
  have hin : inner ℂ u v' = (‖z‖ : ℂ) := by
    rw [hv', inner_smul_right, ← hz, hc]
    split_ifs with h
    · rw [h]; simp
    · have hz0 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
      field_simp
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
  have hre : RCLike.re (inner ℂ u v') = ‖z‖ := by rw [hin]; simp
  have hz1 : ‖z‖ ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) u v
    rw [hu1, hv1, mul_one] at this; exact this
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg _
  have hm : ‖u - v'‖ ^ 2 = 2 - 2 * ‖z‖ := by
    rw [@norm_sub_sq ℂ, hu1, hv'1, hre]; ring
  have hp : ‖u + v'‖ ^ 2 = 2 + 2 * ‖z‖ := by
    rw [@norm_add_sq ℂ, hu1, hv'1, hre]; ring
  have hprod : ‖u - v'‖ * ‖u + v'‖ = 2 * Real.sqrt (1 - ‖z‖ ^ 2) := by
    have h1 : ‖u - v'‖ = Real.sqrt (2 - 2 * ‖z‖) := by
      rw [← hm, Real.sqrt_sq (norm_nonneg _)]
    have h2 : ‖u + v'‖ = Real.sqrt (2 + 2 * ‖z‖) := by
      rw [← hp, Real.sqrt_sq (norm_nonneg _)]
    rw [h1, h2, ← Real.sqrt_mul (by linarith)]
    rw [show (2 - 2 * ‖z‖) * (2 + 2 * ‖z‖) = 2 ^ 2 * (1 - ‖z‖ ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hts := traceSize_le ρ σ u v' hu hv'p
  rw [hprod] at hts
  have hx : 0 ≤ Real.sqrt (1 - ‖z‖ ^ 2) := Real.sqrt_nonneg _
  unfold BosonicLearn.traceDist
  apply ENNReal.toReal_le_of_le_ofReal hx
  apply ENNReal.div_le_of_le_mul
  calc traceSize (ρ - σ) ≤ ENNReal.ofReal (2 * Real.sqrt (1 - ‖z‖ ^ 2)) := hts
    _ = ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2)) * 2 := by
        rw [ENNReal.ofReal_mul (by norm_num), mul_comm]; norm_num

end FvdGAux

open FvdGAux in
theorem solution {I : Type} (ρ σ : State I) :
    (BosonicLearn.traceDist ρ.coefficients σ.coefficients).toReal ≤ purifiedDist ρ.coefficients σ.coefficients := by
  unfold purifiedDist rootFidelity
  set S := {r : ℝ | ∃ u v : Hilbert (I × ℕ), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ Purifies ρ.coefficients u ∧
    Purifies σ.coefficients v ∧ r = ‖inner ℂ u v‖} with hSdef
  set T := (BosonicLearn.traceDist ρ.coefficients σ.coefficients).toReal with hTdef
  have hT0 : 0 ≤ T := ENNReal.toReal_nonneg
  have hT1 : T ≤ 1 := by
    have h := BosonicLearn.traceDist_le_one ρ σ
    have := ENNReal.toReal_mono ENNReal.one_ne_top h
    simpa using this
  have hkey : ∀ r ∈ S, T ≤ Real.sqrt (1 - r ^ 2) := by
    rintro r ⟨u, v, hu1, hv1, hu, hv, rfl⟩
    exact key_bound _ _ u v hu1 hv1 hu hv
  have hS1 : ∀ r ∈ S, 0 ≤ r ∧ r ≤ 1 := by
    rintro r ⟨u, v, hu1, hv1, hu, hv, rfl⟩
    refine ⟨norm_nonneg _, ?_⟩
    have := norm_inner_le_norm (𝕜 := ℂ) u v
    rw [hu1, hv1, mul_one] at this; exact this
  by_cases hS : S.Nonempty
  · have hbdd : BddAbove S := ⟨1, fun r hr => (hS1 r hr).2⟩
    obtain ⟨r0, hr0⟩ := hS
    have hF0 : 0 ≤ sSup S := le_trans (hS1 r0 hr0).1 (le_csSup hbdd hr0)
    have hFle : sSup S ≤ Real.sqrt (1 - T ^ 2) := by
      apply csSup_le ⟨r0, hr0⟩
      intro r hr
      have h1 := hkey r hr
      have hr01 := hS1 r hr
      have h2 : T ^ 2 ≤ 1 - r ^ 2 := by
        have h1' : T ^ 2 ≤ (Real.sqrt (1 - r ^ 2)) ^ 2 := pow_le_pow_left₀ hT0 h1 2
        rwa [Real.sq_sqrt (by nlinarith)] at h1'
      apply Real.le_sqrt_of_sq_le
      linarith
    have hF2 : sSup S ^ 2 ≤ 1 - T ^ 2 := by
      have := pow_le_pow_left₀ hF0 hFle 2
      rwa [Real.sq_sqrt (by nlinarith)] at this
    apply Real.le_sqrt_of_sq_le
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    rw [hS, Real.sSup_empty]
    simpa using hT1
