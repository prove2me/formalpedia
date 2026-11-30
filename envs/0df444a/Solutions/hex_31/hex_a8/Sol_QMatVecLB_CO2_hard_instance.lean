-- Prove2me | solution 1 for QMatVecLB.CO2.hard_instance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:52:01.645135+00:00
-- url     : https://prove2.me/submissions/94099d87-1df3-4ede-91df-49e392e94179

import Mathlib
import Definitions.hex_7e.hex_08.Def_QMatVecLB_CO2_Core
open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt
open scoped BigOperators Matrix
set_option autoImplicit false
namespace QMatVecLB.CO2.HARD
def atx {n : ℕ} (A : RMat n) (v : Fin n → ℝ) : Fin n → ℝ := fun j => ∑ i, A i j * v i
lemma atx_apply {n : ℕ} (A : RMat n) (v : Fin n → ℝ) (j : Fin n) :
    atx A v j = ∑ i, A i j * v i := rfl
lemma atx_sub {n : ℕ} (A : RMat n) (u v : Fin n → ℝ) (j : Fin n) :
    atx A (u - v) j = atx A u j - atx A v j := by
  simp only [atx, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
lemma sumsq_atx_le {n : ℕ} (A : RMat n) (v : Fin n → ℝ) :
    ∑ j, (atx A v j) ^ 2 ≤ (∑ i, ∑ j, A i j ^ 2) * ∑ i, v i ^ 2 := by
  calc ∑ j, (atx A v j) ^ 2 ≤ ∑ j, (∑ i, A i j ^ 2) * ∑ i, v i ^ 2 :=
        Finset.sum_le_sum fun _ _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ i, ∑ j, A i j ^ 2) * ∑ i, v i ^ 2 := by
        rw [← Finset.sum_mul, Finset.sum_comm]
lemma bilin {n : ℕ} (A : RMat n) (u v : Fin n → ℝ) :
    ∑ j, atx A u j * atx A v j = u ⬝ᵥ ((A * Aᵀ) *ᵥ v) := by
  simp only [atx, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
lemma normsq {n : ℕ} (x : RVec n) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]
lemma single_le {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
  Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
lemma atx_add {n : ℕ} (A : RMat n) (u v : Fin n → ℝ) (j : Fin n) :
    atx A (u + v) j = atx A u j + atx A v j := by
  simp only [atx, Pi.add_apply, mul_add, Finset.sum_add_distrib]
lemma atx_lin {n : ℕ} (A : RMat n) (a b : ℝ) (u v : Fin n → ℝ) (j : Fin n) :
    atx A (fun i => a * u i + b * v i) j = a * atx A u j + b * atx A v j := by
  simp only [atx, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring
lemma quad_diff_sq {n : ℕ} (A : RMat n) (u v : Fin n → ℝ) :
    (∑ j, atx A u j ^ 2 - ∑ j, atx A v j ^ 2) ^ 2 ≤
      ((∑ i, ∑ j, A i j ^ 2) * ∑ i, (u - v) i ^ 2) *
      ((∑ i, ∑ j, A i j ^ 2) * ∑ i, (u + v) i ^ 2) := by
  have h : ∑ j, atx A u j ^ 2 - ∑ j, atx A v j ^ 2 =
      ∑ j, atx A (u - v) j * atx A (u + v) j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [atx_sub, atx_add]; ring
  rw [h]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  exact mul_le_mul (sumsq_atx_le A _) (sumsq_atx_le A _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
lemma hardF_eq {n : ℕ} [NeZero n] (α β : ℝ) (A : RMat n) (x : RVec n) :
    hardF α β A x = α / 2 * ∑ j, (atx A (fun i => x i) j) ^ 2 + β * x 0 := rfl
lemma n_ge_one (n : ℕ) [NeZero n] : (1 : ℝ) ≤ n := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
lemma vsub {n : ℕ} (x y : RVec n) : (fun i => (x - y) i) = (fun i => x i) - (fun i => y i) := by
  funext i; simp
lemma vadd {n : ℕ} (x y : RVec n) : (fun i => (x + y) i) = (fun i => x i) + (fun i => y i) := by
  funext i; simp
lemma coord_le {n : ℕ} (x : RVec n) (i : Fin n) : |x i| ≤ ‖x‖ := by
  have h1 : x i ^ 2 ≤ ‖x‖ ^ 2 := by rw [normsq]; exact single_le (fun j => x j) i
  have := sq_le_sq.mp h1
  rwa [abs_norm] at this
theorem functionClass {n : ℕ} [NeZero n] (A : RMat n) (hA : A ∈ goodSet n) :
    FunctionClass n (hardF (hardAlpha n) (hardBeta n) A) := by
  obtain ⟨hF, hlow⟩ := hA
  have hn := n_ge_one n
  set N : ℝ := (n : ℝ) with hN
  set F : ℝ := ∑ i, ∑ j, A i j ^ 2 with hFdef
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hNpos : 0 < N := by linarith
  have hα : hardAlpha n = 1 / (4 * N ^ 2) := rfl
  have hβ : hardBeta n = 1 / (8 * N ^ 14) := rfl
  have hβle : hardBeta n ≤ 1 / 8 := by
    rw [hβ]; apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have : 1 ≤ N ^ 14 := one_le_pow₀ hn
    linarith
  have hβ0 : 0 ≤ hardBeta n := by rw [hβ]; positivity
  have hαF : hardAlpha n * F ≤ 1 / 2 := by
    rw [hα, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith
  have hα0 : 0 ≤ hardAlpha n := by rw [hα]; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · 
    refine ⟨hardAlpha n • (A * Aᵀ), WithLp.toLp 2 (fun i => if i = 0 then hardBeta n else 0), 0,
      ?_, ?_⟩
    · unfold Matrix.IsSymm
      rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
    · intro x
      have h1 : ∑ i, ∑ j, x i * (hardAlpha n • (A * Aᵀ)) i j * x j =
          hardAlpha n * ((fun i => x i) ⬝ᵥ ((A * Aᵀ) *ᵥ (fun i => x i))) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [h1, ← bilin, hardF_eq]
      simp only [WithLp.ofLp_toLp, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        add_zero]
      simp only [sq]; ring
  · 
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    have hx' : ‖x‖ ≤ 1 := hx
    have hy' : ‖y‖ ≤ 1 := hy
    rw [hardF_eq, hardF_eq]
    set s := ‖x - y‖ with hs
    have hs0 : 0 ≤ s := norm_nonneg _
    have hD := quad_diff_sq A (fun i => x i) (fun i => y i)
    rw [← vsub, ← vadd] at hD
    have h1 : ∑ i, (x - y) i ^ 2 = s ^ 2 := (normsq _).symm
    have h2 : ∑ i, (x + y) i ^ 2 ≤ 4 := by
      rw [← normsq]
      have : ‖x + y‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
      nlinarith [norm_nonneg (x + y)]
    rw [h1] at hD
    set D := ∑ j, atx A (fun i => x i) j ^ 2 - ∑ j, atx A (fun i => y i) j ^ 2
    have hD2 : D ^ 2 ≤ (4 * N ^ 2 * s) ^ 2 := by
      refine hD.trans ?_
      have hFs : F * ∑ i, (x + y) i ^ 2 ≤ 2 * N ^ 2 * 4 :=
        mul_le_mul hF h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      have hFs2 : F * s ^ 2 ≤ 2 * N ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right hF (sq_nonneg _)
      calc F * s ^ 2 * (F * ∑ i, (x + y) i ^ 2) ≤ (2 * N ^ 2 * s ^ 2) * (2 * N ^ 2 * 4) :=
            mul_le_mul hFs2 hFs (mul_nonneg hF0 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
              (by positivity)
        _ = (4 * N ^ 2 * s) ^ 2 := by ring
    have hDabs : |D| ≤ 4 * N ^ 2 * s := by
      have := sq_le_sq.mp hD2
      rwa [abs_of_nonneg (by positivity : (0:ℝ) ≤ 4 * N ^ 2 * s)] at this
    have hx0 : |x 0 - y 0| ≤ s := by
      have := coord_le (x - y) 0
      simpa using this
    have heq : hardAlpha n / 2 * ∑ j, atx A (fun i => x i) j ^ 2 + hardBeta n * x 0 -
        (hardAlpha n / 2 * ∑ j, atx A (fun i => y i) j ^ 2 + hardBeta n * y 0) =
        hardAlpha n / 2 * D + hardBeta n * (x 0 - y 0) := by ring
    rw [heq]
    have hαD : |hardAlpha n / 2 * D| ≤ s / 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc hardAlpha n / 2 * |D| ≤ hardAlpha n / 2 * (4 * N ^ 2 * s) :=
            mul_le_mul_of_nonneg_left hDabs (by positivity)
        _ = s / 2 := by rw [hα]; field_simp
    have hβx : |hardBeta n * (x 0 - y 0)| ≤ s / 8 := by
      rw [abs_mul, abs_of_nonneg hβ0]
      calc hardBeta n * |x 0 - y 0| ≤ 1 / 8 * s := mul_le_mul hβle hx0 (abs_nonneg _) (by norm_num)
        _ = s / 8 := by ring
    calc |hardAlpha n / 2 * D + hardBeta n * (x 0 - y 0)| ≤
        |hardAlpha n / 2 * D| + |hardBeta n * (x 0 - y 0)| := abs_add_le _ _
      _ ≤ s := by linarith
  · 
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    rw [hardF_eq, hardF_eq, hardF_eq]
    have hlin : (fun i => (a • x + b • y) i) = fun i => a * x i + b * y i := by funext i; simp
    rw [hlin]
    simp only [atx_lin, smul_eq_mul]
    set P := ∑ j, (atx A (fun i => x i) j - atx A (fun i => y i) j) ^ 2 with hP
    have hsum : ∑ j, (a * atx A (fun i => x i) j + b * atx A (fun i => y i) j) ^ 2 =
        a * ∑ j, atx A (fun i => x i) j ^ 2 + b * ∑ j, atx A (fun i => y i) j ^ 2 - a * b * P := by
      rw [hP, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hb' : b = 1 - a := by linarith
      subst hb'; ring
    have hQ : ‖x - y‖ ^ 2 ≤ N ^ 12 * P := by
      rw [normsq]
      have := hlow (fun i => (x - y) i)
      rw [hP]
      convert this using 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← atx_sub, ← vsub]; rfl
    have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hsum]
    have hab0 : 0 ≤ a * b := mul_nonneg ha hb
    have key : 1 / (10 * N ^ 14) / 2 * ‖x - y‖ ^ 2 ≤ hardAlpha n / 2 * P := by
      calc 1 / (10 * N ^ 14) / 2 * ‖x - y‖ ^ 2 ≤ 1 / (10 * N ^ 14) / 2 * (N ^ 12 * P) :=
            mul_le_mul_of_nonneg_left hQ (by positivity)
        _ = P / (20 * N ^ 2) := by field_simp; ring
        _ ≤ P / (8 * N ^ 2) := div_le_div_of_nonneg_left hP0 (by positivity) (by nlinarith)
        _ = hardAlpha n / 2 * P := by rw [hα]; field_simp; ring
    have := mul_le_mul_of_nonneg_left key hab0
    have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
    rw [h0]
    simp only [smul_eq_mul]
    have e : ((n : ℝ)) = N := rfl
    rw [e]
    linarith [this]
  · 
    intro x hx
    have hx' : ‖x‖ ≤ 1 := hx
    rw [hardF_eq]
    have hq : ∑ j, atx A (fun i => x i) j ^ 2 ≤ 2 * N ^ 2 := by
      refine (sumsq_atx_le A _).trans ?_
      have : ∑ i, x i ^ 2 ≤ 1 := by rw [← normsq]; nlinarith [norm_nonneg x]
      calc F * ∑ i, x i ^ 2 ≤ 2 * N ^ 2 * 1 :=
            mul_le_mul hF this (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = 2 * N ^ 2 := by ring
    have hq0 : 0 ≤ ∑ j, atx A (fun i => x i) j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hx0 : |x 0| ≤ 1 := (coord_le x 0).trans hx'
    have h1 : hardAlpha n / 2 * ∑ j, atx A (fun i => x i) j ^ 2 ≤ 1 / 4 := by
      calc hardAlpha n / 2 * ∑ j, atx A (fun i => x i) j ^ 2 ≤ hardAlpha n / 2 * (2 * N ^ 2) :=
            mul_le_mul_of_nonneg_left hq (by positivity)
        _ = 1 / 4 := by rw [hα]; field_simp
    have h2 : |hardBeta n * x 0| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_nonneg hβ0]
      calc hardBeta n * |x 0| ≤ 1 / 8 * 1 := mul_le_mul hβle hx0 (abs_nonneg _) (by norm_num)
        _ = 1 / 8 := by ring
    have h3 : 0 ≤ hardAlpha n / 2 * ∑ j, atx A (fun i => x i) j ^ 2 := by positivity
    rw [abs_le] at h2 ⊢
    constructor <;> linarith [h2.1, h2.2]
lemma sum_sq_eq_zero {n : ℕ} (v : Fin n → ℝ) (h : ∑ i, v i ^ 2 ≤ 0) : v = 0 := by
  have h0 : ∑ i, v i ^ 2 = 0 := le_antisymm h (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at h0
  funext i; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (h0 i (Finset.mem_univ _))
theorem precision {n : ℕ} [NeZero n] (A : RMat n) (hA : A ∈ goodSet n) (x : RVec n)
    (hx : optimizerSuccess (hardF (hardAlpha n) (hardBeta n) A) x) :
    |-(2 * (n : ℝ) ^ 12) * x 0 - invCorner A| ≤ 1 / (n : ℝ) ^ 5 := by
  obtain ⟨_, hlow⟩ := hA
  have hn := n_ge_one n
  set N : ℝ := (n : ℝ) with hN
  have hNpos : 0 < N := by linarith
  have hα : hardAlpha n = 1 / (4 * N ^ 2) := rfl
  have hβ : hardBeta n = 1 / (8 * N ^ 14) := rfl
  set B : RMat n := A * Aᵀ with hB
  have hlow' : ∀ v : Fin n → ℝ, ∑ i, v i ^ 2 ≤ N ^ 12 * (v ⬝ᵥ (B *ᵥ v)) := by
    intro v; rw [← bilin]; simpa [sq, atx] using hlow v
  have hdet : B.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hv; apply sum_sq_eq_zero
    have := hlow' v; rw [hBv, dotProduct_zero, mul_zero] at this; exact this
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hdet
  set e : Fin n → ℝ := Pi.single 0 1 with he
  set z : Fin n → ℝ := B⁻¹ *ᵥ e with hz
  have hBz : B *ᵥ z = e := by
    rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBu, Matrix.one_mulVec]
  have hV : invCorner A = z 0 := by
    rw [hz, he, Matrix.mulVec_single_one]; rfl
  set S := ∑ i, z i ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSz : S ≤ N ^ 12 * z 0 := by
    have := hlow' z; rwa [hBz, he, dotProduct_single, mul_one] at this
  have hz0 : z 0 ^ 2 ≤ S := single_le z 0
  have hSle : S ≤ N ^ 24 := by
    have h1 : S ^ 2 ≤ (N ^ 12 * z 0) ^ 2 := pow_le_pow_left₀ hS0 hSz 2
    have h2 : S ^ 2 ≤ N ^ 24 * S := by
      calc S ^ 2 ≤ (N ^ 12 * z 0) ^ 2 := h1
        _ = N ^ 24 * z 0 ^ 2 := by ring
        _ ≤ N ^ 24 * S := mul_le_mul_of_nonneg_left hz0 (by positivity)
    rcases hS0.eq_or_lt with h | h
    · rw [← h]; positivity
    · exact le_of_mul_le_mul_right (by nlinarith [h2] : S * S ≤ N ^ 24 * S) h
  set c : ℝ := 1 / (2 * N ^ 12) with hc
  have hcαβ : hardAlpha n * c = hardBeta n := by rw [hα, hβ, hc]; field_simp <;> ring
  set xs : Fin n → ℝ := (-c) • z with hxs
  have hBxs : B *ᵥ xs = (-c) • e := by rw [hxs, Matrix.mulVec_smul, hBz]
  set xst : RVec n := WithLp.toLp 2 xs with hxst
  have hxst_ball : xst ∈ unitBall n := by
    show ‖xst‖ ≤ 1
    have h1 : ‖xst‖ ^ 2 = c ^ 2 * S := by
      rw [normsq, hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hxst, hxs]; ring
    have h2 : ‖xst‖ ^ 2 ≤ 1 := by
      rw [h1]
      calc c ^ 2 * S ≤ c ^ 2 * N ^ 24 := mul_le_mul_of_nonneg_left hSle (sq_nonneg _)
        _ = 1 / 4 := by rw [hc]; field_simp <;> ring
        _ ≤ 1 := by norm_num
    nlinarith [norm_nonneg xst]
  set u : Fin n → ℝ := fun i => x i with hu
  set d : Fin n → ℝ := u - xs with hd
  have hgap : hardF (hardAlpha n) (hardBeta n) A x - hardF (hardAlpha n) (hardBeta n) A xst =
      hardAlpha n / 2 * ∑ j, atx A d j ^ 2 := by
    rw [hardF_eq, hardF_eq]
    have hu' : (fun i => x i) = d + xs := by rw [hd]; funext i; simp [hu]
    have hx' : (fun i => xst i) = xs := rfl
    rw [hu', hx']
    have hcross : ∑ j, atx A d j * atx A xs j = -c * d 0 := by
      rw [bilin, hBxs, dotProduct_smul, he, dotProduct_single]; simp
    have hsplit : ∑ j, atx A (d + xs) j ^ 2 =
        ∑ j, atx A d j ^ 2 + 2 * ∑ j, atx A d j * atx A xs j + ∑ j, atx A xs j ^ 2 := by
      simp only [atx_add]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    have hx0 : x 0 = d 0 + xs 0 := by simp [hd, hu]
    have hxst0 : xst 0 = xs 0 := rfl
    rw [hsplit, hcross, hx0, hxst0]
    have : hardBeta n * d 0 = hardAlpha n * c * d 0 := by rw [hcαβ]
    linarith [this]
  obtain ⟨_, hsucc⟩ := hx
  have hε := hsucc xst hxst_ball
  rw [hgap] at hε
  set P := ∑ j, atx A d j ^ 2 with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hPle : P ≤ 1 / (90 * N ^ 47) := by
    rw [hα] at hε
    have e1 : P = 8 * N ^ 2 * (1 / (4 * N ^ 2) / 2 * P) := by field_simp <;> ring
    rw [e1]
    calc 8 * N ^ 2 * (1 / (4 * N ^ 2) / 2 * P) ≤ 8 * N ^ 2 * (1 / (720 * N ^ 49)) :=
          mul_le_mul_of_nonneg_left hε (by positivity)
      _ = 1 / (90 * N ^ 47) := by field_simp <;> ring
  have hdS : ∑ i, d i ^ 2 ≤ 1 / (90 * N ^ 35) := by
    calc ∑ i, d i ^ 2 ≤ N ^ 12 * P := by
          have := hlow d; rw [hP]; exact this
      _ ≤ N ^ 12 * (1 / (90 * N ^ 47)) := mul_le_mul_of_nonneg_left hPle (by positivity)
      _ = 1 / (90 * N ^ 35) := by field_simp <;> ring
  have hd0 : d 0 ^ 2 ≤ 1 / (90 * N ^ 35) := (single_le d 0).trans hdS
  have htarget : -(2 * N ^ 12) * x 0 - invCorner A = -(2 * N ^ 12) * d 0 := by
    rw [hV]
    have : x 0 = d 0 + xs 0 := by simp [hd, hu]
    rw [this]
    have hxs0 : xs 0 = -c * z 0 := by simp [hxs]
    rw [hxs0, hc]; field_simp <;> ring
  have e2 : ((n : ℝ)) = N := rfl
  rw [htarget]
  have hsq : (-(2 * N ^ 12) * d 0) ^ 2 ≤ (1 / N ^ 5) ^ 2 := by
    calc (-(2 * N ^ 12) * d 0) ^ 2 = 4 * N ^ 24 * d 0 ^ 2 := by ring
      _ ≤ 4 * N ^ 24 * (1 / (90 * N ^ 35)) := mul_le_mul_of_nonneg_left hd0 (by positivity)
      _ = 4 / (90 * N ^ 11) := by field_simp <;> ring
      _ ≤ 1 / N ^ 10 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : N ^ 10 ≤ N ^ 11 := pow_le_pow_right₀ hn (by norm_num)
          nlinarith [pow_pos hNpos 10]
      _ = (1 / N ^ 5) ^ 2 := by ring
  have := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / N ^ 5)] at this
end QMatVecLB.CO2.HARD
open QMatVecLB.CO2 in
theorem solution (n : ℕ) [NeZero n] (A : RMat n) (hA : A ∈ goodSet n) :
    FunctionClass n (hardF (hardAlpha n) (hardBeta n) A) ∧
    ∀ x : RVec n, optimizerSuccess (hardF (hardAlpha n) (hardBeta n) A) x →
      |-(2 * (n : ℝ) ^ 12) * x 0 - invCorner A| ≤ 1 / (n : ℝ) ^ 5 :=
  ⟨QMatVecLB.CO2.HARD.functionClass A hA, fun x hx => QMatVecLB.CO2.HARD.precision A hA x hx⟩
