-- Prove2me | solution 1 for TaoFinitaryISP.isp2_imp_fisp0
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-11T14:06:53.88445+00:00
-- url     : https://prove2.me/submissions/48809d1c-82be-4d8a-ab59-7129e6688ced

import Mathlib
import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
import Theorems.hex_46.hex_23.Thm_TaoFinitaryISP_lemma3_ii
section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
/-!
# Blueprint: Tao (2010), Conjecture 7, ISP2 ⇔ FISP0, both directions

Every `sorry` below is a stub proved in a `Part<X>.lean` file; the two directions and the
equivalence at the end are proved from the stubs here.
-/
/-! ## Finite coordinate spaces inside `ℓ²` -/
/-- Zero extension `ℓ²(K) → ℓ²(ℕ)`: `v ↦ Σ_{i<K} v_i e_i`. -/
noncomputable def ext (K : ℕ) : Fin2 K →L[ℂ] L2 :=
  ∑ i : Fin K, (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 (i : ℕ)).comp
    (EuclideanSpace.proj i)

/-- Truncation `ℓ²(ℕ) → ℓ²(K)`: `x ↦ (x_0, …, x_{K-1})`. -/
noncomputable def trunc (K : ℕ) : L2 →L[ℂ] Fin2 K :=
  (EuclideanSpace.equiv (Fin K) ℂ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin K => lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 (i : ℕ))

/-- The zero extension of an operator on `ℓ²(K)` to `ℓ²(ℕ)`. -/
noncomputable def extend (K : ℕ) (T : Fin2 K →L[ℂ] Fin2 K) : L2 →L[ℂ] L2 :=
  (ext K).comp (T.comp (trunc K))

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartA
open TaoFinitaryISP TaoFinitaryISP.FISP
theorem ext_eq_sum (K : ℕ) (v : Fin2 K) :
    ext K v = ∑ i : Fin K, lp.single 2 (i : ℕ) (v i) := by
  simp [ext]

theorem ext_apply (K : ℕ) (v : Fin2 K) (i : ℕ) : ext K v i = finSeq v i := by
  rw [ext_eq_sum, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.single_apply, finSeq]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro b _ hb
      rw [Pi.single_apply, if_neg]
      intro e; exact hb (Fin.ext e.symm)
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    rw [Pi.single_apply, if_neg]
    intro e; exact h (e ▸ b.2)

end TaoFinitaryISP.FISP.PartA
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
/-! ### Part A: basic facts -/
alias ext_apply := TaoFinitaryISP.FISP.PartA.ext_apply

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartA
open TaoFinitaryISP TaoFinitaryISP.FISP
theorem trunc_apply (K : ℕ) (x : L2) (i : Fin K) : trunc K x i = x i := by
  simp [trunc]
  rfl

end TaoFinitaryISP.FISP.PartA
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
alias trunc_apply := TaoFinitaryISP.FISP.PartA.trunc_apply

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartA
open TaoFinitaryISP TaoFinitaryISP.FISP
theorem trunc_ext (K : ℕ) (v : Fin2 K) : trunc K (ext K v) = v := by
  ext i
  rw [trunc_apply, ext_apply, finSeq, dif_pos i.2]

end TaoFinitaryISP.FISP.PartA
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
alias trunc_ext := TaoFinitaryISP.FISP.PartA.trunc_ext

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartA
open TaoFinitaryISP TaoFinitaryISP.FISP
theorem inner_ext_ext (K : ℕ) (v w : Fin2 K) : ⟪ext K v, ext K w⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := Finset.range K)]
  · rw [PiLp.inner_apply, ← Fin.sum_univ_eq_sum_range (fun i => ⟪ext K v i, ext K w i⟫_ℂ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ext_apply, ext_apply, finSeq, finSeq, dif_pos i.2, dif_pos i.2]
  · intro i hi
    simp only [Finset.mem_range, not_lt] at hi
    rw [ext_apply, finSeq, dif_neg (by omega), inner_zero_left]

theorem norm_ext (K : ℕ) (v : Fin2 K) : ‖ext K v‖ = ‖v‖ := by
  have h := inner_ext_ext K v v
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖ext K v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

end TaoFinitaryISP.FISP.PartA
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
alias norm_ext := TaoFinitaryISP.FISP.PartA.norm_ext

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartA
open TaoFinitaryISP TaoFinitaryISP.FISP
theorem norm_trunc_le (K : ℕ) (x : L2) : ‖trunc K x‖ ≤ ‖x‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp x
  have hs := (lp.memℓp x).summable hp
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 hs
  have h2 : ‖trunc K x‖ ^ 2 = ∑ i : Fin K, ‖x i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [trunc_apply]
  have h3 : ‖trunc K x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [h2, h1, Fin.sum_univ_eq_sum_range (fun i => ‖x i‖ ^ 2)]
    exact hs.sum_le_tsum _ (fun i _ => by positivity)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3

end TaoFinitaryISP.FISP.PartA
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
alias norm_trunc_le := TaoFinitaryISP.FISP.PartA.norm_trunc_le

alias inner_ext_ext := TaoFinitaryISP.FISP.PartA.inner_ext_ext

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartA
open TaoFinitaryISP TaoFinitaryISP.FISP

theorem ext_trunc_eq_sum (K : ℕ) (x : L2) :
    ext K (trunc K x) = ∑ i ∈ Finset.range K, lp.single 2 i (x i) := by
  rw [ext_eq_sum, ← Fin.sum_univ_eq_sum_range (fun i => lp.single 2 i (x i))]
  simp only [trunc_apply]

/-- `ext K (trunc K x) → x` as `K → ∞`. -/
theorem tendsto_ext_trunc (x : L2) :
    Tendsto (fun K => ext K (trunc K x)) atTop (𝓝 x) := by
  simp only [ext_trunc_eq_sum]
  exact (lp.hasSum_single (p := 2) (by norm_num) x).tendsto_sum_nat

end TaoFinitaryISP.FISP.PartA
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
alias tendsto_ext_trunc := TaoFinitaryISP.FISP.PartA.tendsto_ext_trunc

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartB
open TaoFinitaryISP TaoFinitaryISP.FISP
/-- `coeff T i j` is the `i`-th coordinate of `T e_j`. -/
theorem coeff_eq (T : L2 →L[ℂ] L2) (i j : ℕ) : coeff T i j = T (lp.single 2 j (1 : ℂ)) i := by
  unfold coeff
  rw [lp.inner_single_left]
  simp

/-- `finCoeff` in coordinates. -/
theorem finCoeff_eq {n : ℕ} (T : Fin2 n →L[ℂ] Fin2 n) (i j : ℕ) :
    finCoeff T i j = if h : i < n ∧ j < n then
      T (EuclideanSpace.single (⟨j, h.2⟩ : Fin n) (1 : ℂ)) ⟨i, h.1⟩ else 0 := by
  unfold finCoeff
  split_ifs with h
  · rw [EuclideanSpace.inner_single_left]; simp
  · rfl

theorem trunc_single (K j : ℕ) :
    trunc K (lp.single 2 j (1 : ℂ)) =
      if h : j < K then EuclideanSpace.single (⟨j, h⟩ : Fin K) (1 : ℂ) else 0 := by
  ext i
  rw [trunc_apply, lp.single_apply]
  split_ifs with h
  · rw [PiLp.single_apply]
    by_cases hij : (i : ℕ) = j
    · subst hij; simp
    · rw [Pi.single_eq_of_ne hij, if_neg]; intro h'; exact hij (by rw [h'])
  · rw [Pi.single_eq_of_ne]
    · simp
    · intro h'; exact h (h' ▸ i.2)

end TaoFinitaryISP.FISP.PartB
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
/-! ### Part B: operators, coefficients, tightness transfer -/

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartB
open TaoFinitaryISP TaoFinitaryISP.FISP
theorem norm_extend_le (K : ℕ) (T : Fin2 K →L[ℂ] Fin2 K) : ‖extend K T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  calc ‖extend K T x‖ = ‖ext K (T (trunc K x))‖ := rfl
    _ = ‖T (trunc K x)‖ := norm_ext _ _
    _ ≤ ‖T‖ * ‖trunc K x‖ := T.le_opNorm _
    _ ≤ ‖T‖ * ‖x‖ := mul_le_mul_of_nonneg_left (norm_trunc_le _ _) (norm_nonneg _)

end TaoFinitaryISP.FISP.PartB
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
alias norm_extend_le := TaoFinitaryISP.FISP.PartB.norm_extend_le

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartB
open TaoFinitaryISP TaoFinitaryISP.FISP
theorem coeff_extend (K : ℕ) (T : Fin2 K →L[ℂ] Fin2 K) : coeff (extend K T) = finCoeff T := by
  funext i j
  rw [coeff_eq, finCoeff_eq]
  simp only [extend, ContinuousLinearMap.comp_apply, ext_apply, trunc_single]
  unfold finSeq
  by_cases hi : i < K
  · by_cases hj : j < K
    · rw [dif_pos hj, dif_pos hi, dif_pos ⟨hi, hj⟩]
    · simp [hj]
  · simp [hi]

end TaoFinitaryISP.FISP.PartB
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
alias coeff_extend := TaoFinitaryISP.FISP.PartB.coeff_extend

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartB
open TaoFinitaryISP TaoFinitaryISP.FISP
theorem extend_ext (K : ℕ) (T : Fin2 K →L[ℂ] Fin2 K) (v : Fin2 K) :
    extend K T (ext K v) = ext K (T v) := by
  simp only [extend, ContinuousLinearMap.comp_apply, trunc_ext]

theorem extend_pow_apply (K : ℕ) (T : Fin2 K →L[ℂ] Fin2 K) (n : ℕ) (v : Fin2 K) :
    (extend K T ^ n) (ext K v) = ext K ((T ^ n) v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, ih, extend_ext,
      ContinuousLinearMap.mul_apply]

end TaoFinitaryISP.FISP.PartB
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
alias extend_pow_apply := TaoFinitaryISP.FISP.PartB.extend_pow_apply

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartB
open TaoFinitaryISP TaoFinitaryISP.FISP
theorem isFTight_mono {F G : ℕ → ℕ} (hFG : ∀ k, F k ≤ G k) {a : ℕ → ℕ → ℂ}
    (h : IsFTight F a) : IsFTight G a := by
  intro N hN
  obtain ⟨h1, h2⟩ := h N hN
  refine ⟨fun i hi => le_trans (ENNReal.tsum_le_tsum fun j => ?_) (h1 i hi),
    fun j hj => le_trans (ENNReal.tsum_le_tsum fun i => ?_) (h2 j hj)⟩
  · by_cases h3 : G N ≤ j + 1
    · rw [if_pos h3, if_pos ((hFG N).trans h3)]
    · rw [if_neg h3]; exact bot_le
  · by_cases h3 : G N ≤ i + 1
    · rw [if_pos h3, if_pos ((hFG N).trans h3)]
    · rw [if_neg h3]; exact bot_le

end TaoFinitaryISP.FISP.PartB
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
alias isFTight_mono := TaoFinitaryISP.FISP.PartB.isFTight_mono

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartB
open TaoFinitaryISP TaoFinitaryISP.FISP

end TaoFinitaryISP.FISP.PartB
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartB
open TaoFinitaryISP TaoFinitaryISP.FISP

end TaoFinitaryISP.FISP.PartB
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartB
open TaoFinitaryISP TaoFinitaryISP.FISP

end TaoFinitaryISP.FISP.PartB
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartB
open TaoFinitaryISP TaoFinitaryISP.FISP
/-- Powers of a uniformly bounded, strongly convergent sequence converge strongly. -/
theorem tendsto_pow_apply (S : ℕ → (L2 →L[ℂ] L2)) (T : L2 →L[ℂ] L2) (hS : ∀ k, ‖S k‖ ≤ 1)
    (hST : ∀ x, Tendsto (fun k => S k x) atTop (𝓝 (T x))) (n : ℕ) (x : L2) :
    Tendsto (fun k => (S k ^ n) x) atTop (𝓝 ((T ^ n) x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', ContinuousLinearMap.mul_apply]
    rw [tendsto_iff_norm_sub_tendsto_zero] at ih ⊢
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp (hST ((T ^ n) x)))
    have h3 := ih.add h2
    rw [add_zero] at h3
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h3
    have e : S k ((S k ^ n) x) - T ((T ^ n) x) =
        S k ((S k ^ n) x - (T ^ n) x) + (S k ((T ^ n) x) - T ((T ^ n) x)) := by
      rw [map_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    calc ‖S k ((S k ^ n) x - (T ^ n) x)‖ ≤ ‖S k‖ * ‖(S k ^ n) x - (T ^ n) x‖ := (S k).le_opNorm _
      _ ≤ 1 * ‖(S k ^ n) x - (T ^ n) x‖ := by gcongr; exact hS k
      _ = _ := one_mul _

end TaoFinitaryISP.FISP.PartB
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
alias tendsto_pow_apply := TaoFinitaryISP.FISP.PartB.tendsto_pow_apply

/-! ## Direction FISP0 ⇒ ISP2 -/

/-! ### Part C: the barrier dichotomy -/

/-! ### Part D: case A (not a barrier), by Lemma 4 (ii) -/

/-! ### The faster growth function -/

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartA
open TaoFinitaryISP TaoFinitaryISP.FISP

end TaoFinitaryISP.FISP.PartA
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartA
open TaoFinitaryISP TaoFinitaryISP.FISP

end TaoFinitaryISP.FISP.PartA
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
/-! ### Part E: `Fpr` -/

/-! ### Part F: the localisation estimate (the step the post leaves unproved) -/

/-! ### Part G: case B (a barrier), by FISP0 at `Fpr F` -/

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartH
open TaoFinitaryISP TaoFinitaryISP.FISP
/-! ### Operator powers of a contraction -/
lemma norm_pow_apply_le {A : L2 →L[ℂ] L2} (hA : ‖A‖ ≤ 1) (n : ℕ) (x : L2) :
    ‖(A ^ n) x‖ ≤ ‖x‖ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    change ‖(A ^ n) (A x)‖ ≤ _
    exact (ih _).trans ((A.le_opNorm x).trans (by nlinarith [norm_nonneg x]))

/-- Uniformly contractive, strongly convergent operators applied to a convergent sequence. -/
lemma tendsto_apply_seq {A : ℕ → L2 →L[ℂ] L2} {B : L2 →L[ℂ] L2}
    (hA : ∀ k x, ‖A k x‖ ≤ ‖x‖) (hAB : ∀ x, Tendsto (fun k => A k x) atTop (𝓝 (B x)))
    {xs : ℕ → L2} {x : L2} (hx : Tendsto xs atTop (𝓝 x)) :
    Tendsto (fun k => A k (xs k)) atTop (𝓝 (B x)) := by
  have h1 : Tendsto (fun k => A k (xs k - x)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun k => hA k (xs k - x))
    exact tendsto_iff_norm_sub_tendsto_zero.mp hx
  have := h1.add (hAB x)
  simp only [zero_add, map_sub, sub_add_cancel] at this
  exact this

/-! ### The normalised truncation -/
/-- `trunc K x / ‖trunc K x‖`. -/
noncomputable def ntrunc (K : ℕ) (x : L2) : Fin2 K :=
  ((‖trunc K x‖⁻¹ : ℝ) : ℂ) • trunc K x

lemma norm_ntrunc (K : ℕ) (x : L2) (h : trunc K x ≠ 0) : ‖ntrunc K x‖ = 1 := by
  unfold ntrunc
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)

lemma inner_ntrunc {K : ℕ} (T : Fin2 K →L[ℂ] Fin2 K) (n : ℕ) (x y : L2) :
    ‖⟪(T ^ n) (ntrunc K x), ntrunc K y⟫_ℂ‖ =
      ‖trunc K x‖⁻¹ * ‖trunc K y‖⁻¹ * ‖⟪(T ^ n) (trunc K x), trunc K y⟫_ℂ‖ := by
  unfold ntrunc
  rw [map_smul, inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), mul_assoc]

lemma tailSq_le_mul {x y : ℕ → ℂ} {c : ℝ≥0∞}
    (h : ∀ i, (‖x i‖₊ : ℝ≥0∞) ^ 2 ≤ c * (‖y i‖₊ : ℝ≥0∞) ^ 2) (M : ℕ) :
    tailSq x M ≤ c * tailSq y M := by
  unfold tailSq
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  split_ifs
  · exact h i
  · simp

lemma enorm_finSeq_ntrunc_sq (K : ℕ) (x : L2) (i : ℕ) :
    (‖finSeq (ntrunc K x) i‖₊ : ℝ≥0∞) ^ 2 ≤
      (‖((‖trunc K x‖⁻¹ : ℝ) : ℂ)‖₊ : ℝ≥0∞) ^ 2 * (‖x i‖₊ : ℝ≥0∞) ^ 2 := by
  unfold finSeq
  split_ifs with hi
  · unfold ntrunc
    rw [PiLp.smul_apply, trunc_apply, smul_eq_mul, nnnorm_mul, ENNReal.coe_mul, mul_pow]
  · simp

/-- The scaling factor `‖trunc K x‖⁻²` is at most `2` once `‖trunc K x‖² > 1/2`. -/
lemma scale_le_two (K : ℕ) (x : L2) (h : 1 / 2 < ‖trunc K x‖ ^ 2) :
    (‖((‖trunc K x‖⁻¹ : ℝ) : ℂ)‖₊ : ℝ≥0∞) ^ 2 ≤ 2 := by
  have hpos : 0 < ‖trunc K x‖ := by
    rcases (norm_nonneg (trunc K x)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at h; norm_num at h
  have hr : (‖trunc K x‖⁻¹) ^ 2 ≤ 2 := by
    rw [inv_pow]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have : (‖((‖trunc K x‖⁻¹ : ℝ) : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal (‖trunc K x‖⁻¹) := by
    rw [ENNReal.ofReal]
    congr 1
    ext
    simp
  rw [this, ← ENNReal.ofReal_pow (by positivity)]
  calc ENNReal.ofReal ((‖trunc K x‖⁻¹) ^ 2) ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hr
    _ = 2 := by simp

lemma two_mul_inv_two_mul (a : ℕ) :
    2 * (((2 * a : ℕ) : ℝ≥0∞))⁻¹ = ((a : ℝ≥0∞))⁻¹ := by
  push_cast
  rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- Sequence tightness gives tuple tightness for the initial segments. -/
lemma isTupleTight_ofFn {F : ℕ → ℕ} {N : ℕ → ℕ} {x : ℕ → ℂ} (h : IsSeqTight F N x) (m : ℕ) :
    IsTupleTight F (List.ofFn fun i : Fin m => N i) x := by
  intro k hk
  rw [List.getElem_ofFn]
  refine (h k).trans_eq ?_
  rcases k with _ | k
  · simp
  · simp

/-- The normalised truncation of a `2F`-sequence-tight vector is `F`-tuple-tight. -/
lemma isTupleTight_ntrunc {F : ℕ → ℕ} {N : ℕ → ℕ} (K : ℕ) (x : L2)
    (hx : IsSeqTight (fun k => 2 * F k) N (fun i => x i)) (h : 1 / 2 < ‖trunc K x‖ ^ 2) (m : ℕ) :
    IsTupleTight F (List.ofFn fun i : Fin m => N i) (finSeq (ntrunc K x)) := by
  have h2 := isTupleTight_ofFn hx m
  intro k hk
  calc tailSq (finSeq (ntrunc K x)) _
      ≤ (‖((‖trunc K x‖⁻¹ : ℝ) : ℂ)‖₊ : ℝ≥0∞) ^ 2 * tailSq (fun i => x i) _ :=
        tailSq_le_mul (enorm_finSeq_ntrunc_sq K x) _
    _ ≤ 2 * (((2 * F ((0 :: List.ofFn fun i : Fin m => N i)[k]'(by simp at hk ⊢; omega)) : ℕ)
          : ℝ≥0∞))⁻¹ := by
        gcongr
        · exact scale_le_two K x h
        · exact h2 k hk
    _ = _ := two_mul_inv_two_mul _

/-! ### The eventual inner-product bound -/
/-- Along `K_k → ∞`, the truncated inner products converge to `⟪Sⁿ v, w⟫`. -/
lemma tendsto_inner_trunc (F : ℕ → ℕ) (Ts : ∀ k, Fin2 (F k) →L[ℂ] Fin2 (F k))
    (hTs : ∀ k, ‖Ts k‖ ≤ 1) (φ : ℕ → ℕ) (hK : Tendsto (fun k => F (φ k)) atTop atTop)
    (S : L2 →L[ℂ] L2)
    (hconv : ∀ x, Tendsto (fun k => extend (F (φ k)) (Ts (φ k)) x) atTop (𝓝 (S x)))
    (n : ℕ) (v w : L2) :
    Tendsto (fun k => ⟪(Ts (φ k) ^ n) (trunc (F (φ k)) v), trunc (F (φ k)) w⟫_ℂ) atTop
      (𝓝 ⟪(S ^ n) v, w⟫_ℂ) := by
  have hv := (tendsto_ext_trunc v).comp hK
  have hw := (tendsto_ext_trunc w).comp hK
  have hpow := tendsto_pow_apply (fun k => extend (F (φ k)) (Ts (φ k))) S
    (fun k => (norm_extend_le _ _).trans (hTs _)) hconv n
  have hA := tendsto_apply_seq (A := fun k => extend (F (φ k)) (Ts (φ k)) ^ n)
    (fun k x => norm_pow_apply_le ((norm_extend_le _ _).trans (hTs _)) n x) hpow hv
  have := Tendsto.inner (𝕜 := ℂ) hA hw
  refine this.congr fun k => ?_
  simp only [Function.comp_apply]
  rw [extend_pow_apply, inner_ext_ext]

/-! ### Assembly -/
/-- No good tuple for `T` at level `N*`: the negation of FISP0's conclusion for one operator. -/
def NoGood (F : ℕ → ℕ) (𝒯 : Set (List ℕ)) (Nstar : ℕ) (T : Fin2 (F Nstar) →L[ℂ] Fin2 (F Nstar)) :
    Prop :=
  ∀ l ∈ 𝒯, (∀ x ∈ l, x < Nstar) → ∀ v w : Fin2 (F Nstar), ‖v‖ = 1 → ‖w‖ = 1 →
    IsTupleTight F l (finSeq v) → IsTupleTight F l (finSeq w) →
    ¬ ∀ n ≤ F (l.getLast?.getD 0), ‖⟪(T ^ n) v, w⟫_ℂ‖ ≤ 1 / (F (l.getLast?.getD 0) : ℝ)

lemma trunc_ne_zero {K : ℕ} {x : L2} (h : 1 / 2 < ‖trunc K x‖ ^ 2) : trunc K x ≠ 0 := by
  intro h0; rw [h0, norm_zero] at h; norm_num at h

theorem main (hisp : ISP2) (F : ℕ → ℕ) (hF : IsGrowthFunction F) (𝒯 : Set (List ℕ))
    (h𝒯 : IsBarrier 𝒯) (Ts : ∀ N, Fin2 (F N) →L[ℂ] Fin2 (F N)) (hT1 : ∀ N, ‖Ts N‖ ≤ 1)
    (hTt : ∀ N, IsFTight F (finCoeff (Ts N))) (hno : ∀ N, NoGood F 𝒯 N (Ts N)) : False := by
  -- the extended operators and their limit
  set S : ℕ → (L2 →L[ℂ] L2) := fun k => extend (F k) (Ts k) with hSdef
  have hS : ∀ k, ‖S k‖ ≤ 1 ∧ IsFTight F (coeff (S k)) := fun k =>
    ⟨(norm_extend_le _ _).trans (hT1 k), by rw [hSdef]; dsimp only; rw [coeff_extend]; exact hTt k⟩
  obtain ⟨φ, hφ, Sl, hSl1, hSlt, hconv, -⟩ := lemma3_ii F hF S hS
  -- ISP2 at `2F`
  have h2F : IsGrowthFunction (fun k => 2 * F k) := fun a b hab => by
    have := hF hab; dsimp only; omega
  obtain ⟨N, hN, v, w, hv, hw, hvt, hwt, horth⟩ :=
    hisp _ h2F Sl hSl1 (isFTight_mono (fun k => by omega) hSlt)
  obtain ⟨m, hl⟩ := h𝒯.2.1 N hN
  set l := List.ofFn fun i : Fin m => N i with hldef
  set a := l.getLast?.getD 0 with hadef
  have hlinc := h𝒯.1 l hl
  have ha_mem : a ∈ l := by
    rw [hadef, List.getLast?_eq_some_getLast hlinc.1]; exact List.getLast_mem hlinc.1
  have hFa : 0 < (F a : ℝ) := by
    have h0 := hlinc.2.2 a ha_mem
    have := hF h0
    exact_mod_cast (Nat.zero_le _).trans_lt this
  set ε : ℝ := 1 / (2 * F a) with hεdef
  have hε : 0 < ε := by positivity
  -- eventual conditions
  have hK : Tendsto (fun k => F (φ k)) atTop atTop := (hF.comp hφ).tendsto_atTop
  have hnormv : Tendsto (fun k => ‖trunc (F (φ k)) v‖ ^ 2) atTop (𝓝 1) := by
    have := (((tendsto_ext_trunc v).comp hK).norm).pow 2
    simpa [Function.comp_def, norm_ext, hv] using this
  have hnormw : Tendsto (fun k => ‖trunc (F (φ k)) w‖ ^ 2) atTop (𝓝 1) := by
    have := (((tendsto_ext_trunc w).comp hK).norm).pow 2
    simpa [Function.comp_def, norm_ext, hw] using this
  have ev1 := hnormv.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)
  have ev2 := hnormw.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)
  have ev3 : ∀ᶠ k in atTop, N m < φ k := hφ.tendsto_atTop.eventually_gt_atTop _
  have ev4 : ∀ᶠ k in atTop, ∀ n ∈ Finset.range (F a + 1),
      ‖⟪(Ts (φ k) ^ n) (trunc (F (φ k)) v), trunc (F (φ k)) w⟫_ℂ‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro n _
    have := (tendsto_inner_trunc F Ts hT1 φ hK Sl hconv n v w).norm
    rw [horth n, norm_zero] at this
    exact this.eventually_lt_const hε
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := (ev1.and (ev2.and (ev3.and ev4))).exists
  -- the contradiction at level `φ k`
  apply hno (φ k) l hl ?_ (ntrunc _ v) (ntrunc _ w) (norm_ntrunc _ _ (trunc_ne_zero hk1))
    (norm_ntrunc _ _ (trunc_ne_zero hk2)) (isTupleTight_ntrunc _ v hvt hk1 m)
    (isTupleTight_ntrunc _ w hwt hk2 m)
  · intro n hn
    rw [inner_ntrunc]
    have hin := hk4 n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    set p := ‖trunc (F (φ k)) v‖
    set q := ‖trunc (F (φ k)) w‖
    have hp : 0 < p := norm_pos_iff.mpr (trunc_ne_zero hk1)
    have hq : 0 < q := norm_pos_iff.mpr (trunc_ne_zero hk2)
    have hpq : 1 / 2 ≤ p * q := by nlinarith [mul_pos hp hq, sq_nonneg (p * q)]
    have hpq' : p⁻¹ * q⁻¹ ≤ 2 := by
      rw [← mul_inv, inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    calc p⁻¹ * q⁻¹ * ‖⟪(Ts (φ k) ^ n) (trunc (F (φ k)) v), trunc (F (φ k)) w⟫_ℂ‖
        ≤ 2 * ε := by
          apply mul_le_mul hpq' hin.le (norm_nonneg _) (by norm_num)
      _ = 1 / (F a : ℝ) := by rw [hεdef]; field_simp
  · intro x hx
    rw [hldef, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (hN.1 i.2).trans hk3

theorem isp2_imp_fisp0_dev : ISP2 → FISP0 := by
  intro hisp F hF 𝒯 h𝒯
  by_contra hcon
  have : ∀ Nstar, ∃ T : Fin2 (F Nstar) →L[ℂ] Fin2 (F Nstar), ‖T‖ ≤ 1 ∧
      IsFTight F (finCoeff T) ∧ NoGood F 𝒯 Nstar T := by
    intro Nstar
    by_contra hT
    apply hcon
    refine ⟨Nstar, fun T hT1 hTt => ?_⟩
    by_contra hgood
    apply hT
    refine ⟨T, hT1, hTt, fun l hl hlt v w hv hw hvt hwt hall => hgood ⟨l, hl, hlt, v, w, hv, hw,
      hvt, hwt, hall⟩⟩
  choose Ts hT1 hTt hno using this
  exact main hisp F hF 𝒯 h𝒯 Ts hT1 hTt hno

end TaoFinitaryISP.FISP.PartH
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
/-! ## Direction ISP2 ⇒ FISP0 -/
/-! ### Part H: the limit argument -/
alias isp2_imp_fisp0_dev := TaoFinitaryISP.FISP.PartH.isp2_imp_fisp0_dev

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
open TaoFinitaryISP
open TaoFinitaryISP.FISP
theorem solution : ISP2 → FISP0 := by
  exact TaoFinitaryISP.FISP.isp2_imp_fisp0_dev
end
