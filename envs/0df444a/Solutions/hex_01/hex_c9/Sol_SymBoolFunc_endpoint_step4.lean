-- Prove2me | solution 1 for SymBoolFunc.endpoint_step4
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:54:38.085573+00:00
-- url     : https://prove2.me/submissions/b5a5d8c0-68fa-4fb0-838b-17a2453ed3ef

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison
import Theorems.hex_43.hex_1b.Thm_SymBoolFunc_far_end_sum_bound
import Theorems.hex_28.hex_4e.Thm_SymBoolFunc_natDegree_binTransform
import Theorems.hex_5d.hex_a9.Thm_SymBoolFunc_norm_annCoeff_le
import Theorems.hex_b6.hex_21.Thm_SymBoolFunc_norm_binTransform_endpointTest_le
import Theorems.hex_af.hex_1d.Thm_SymBoolFunc_step4_circle

section

namespace SymBoolFunc

open Polynomial Finset

theorem coeffL1Norm_nonneg (P : ℂ[X]) : 0 ≤ coeffL1Norm P :=
  sum_nonneg (fun _ _ ↦ norm_nonneg _)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric

theorem natDegree_endpointTest_le (m : ℕ) (q u : ℝ) : (endpointTest m q u).natDegree ≤ m := by
  unfold endpointTest
  refine natDegree_comp_le.trans ?_
  have h1 : (C (1 / 2 : ℂ) * (X - C (u : ℂ))).natDegree ≤ 1 := by compute_degree
  have h2 : (geomTailPoly m q).natDegree ≤ m := by
    unfold geomTailPoly
    refine natDegree_sum_le_of_forall_le _ _ fun a ha ↦ ?_
    refine natDegree_C_mul_le _ _ |>.trans ?_
    refine natDegree_comp_le.trans ?_
    have h3 : (X - 1 : ℂ[X]).natDegree ≤ 1 := by compute_degree
    rw [descPochhammer_natDegree]
    have := Nat.lt_succ_iff.mp (mem_range.mp ha)
    nlinarith
  nlinarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric

theorem eval_normRootPoly (u : ℂ) (Z : Multiset ℂ) (x : ℂ) :
    (normRootPoly u Z).eval x = (Z.map fun ζ ↦ (x - ζ) / (u - ζ)).prod := by
  rw [normRootPoly, eval_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun ζ _ ↦ ?_
  simp [div_eq_inv_mul]

theorem norm_eval_normRootPoly (u : ℂ) (Z : Multiset ℂ) (x : ℂ) :
    ‖(normRootPoly u Z).eval x‖ = (Z.map fun ζ ↦ ‖x - ζ‖ / ‖u - ζ‖).prod := by
  rw [eval_normRootPoly]
  induction Z using Multiset.induction with
  | empty => simp
  | cons a Z ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih,
      norm_div]

/-- Upper bound from factor bounds. -/
theorem norm_eval_normRootPoly_le {u : ℂ} {Z : Multiset ℂ} {x : ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ζ ∈ Z, ‖x - ζ‖ / ‖u - ζ‖ ≤ c) :
    ‖(normRootPoly u Z).eval x‖ ≤ c ^ Multiset.card Z := by
  rw [norm_eval_normRootPoly]
  induction Z using Multiset.induction with
  | empty => simp
  | cons a Z ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, mul_comm (c ^ _) c]
    exact mul_le_mul (h a (Multiset.mem_cons_self a Z))
      (ih fun ζ hζ ↦ h ζ (Multiset.mem_cons_of_mem hζ))
      (Multiset.prod_nonneg fun y hy ↦ by obtain ⟨ζ, -, rfl⟩ := Multiset.mem_map.mp hy; positivity)
      hc

theorem natDegree_normRootPoly_le (u : ℂ) (Z : Multiset ℂ) :
    (normRootPoly u Z).natDegree ≤ Multiset.card Z := by
  rw [normRootPoly]
  refine (natDegree_multiset_prod_le _).trans ?_
  rw [Multiset.map_map]
  calc ((Z.map ((natDegree) ∘ fun ζ ↦ C (u - ζ)⁻¹ * (X - C ζ))).sum)
      ≤ (Z.map fun _ ↦ 1).sum := Multiset.sum_map_le_sum_map _ _ fun ζ _ ↦ by
        simp only [Function.comp_apply]
        exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
    _ = Multiset.card Z := by simp

/-- A sub-multiset of zeros divides `Q`. -/
theorem prod_X_sub_C_dvd_normRootPoly {u : ℂ} {Z Z' : Multiset ℂ} (hZ' : Z' ≤ Z) :
    (Z'.map fun ζ ↦ X - C ζ).prod ∣ normRootPoly u Z := by
  obtain ⟨Z'', rfl⟩ := Multiset.le_iff_exists_add.mp hZ'
  rw [normRootPoly, Multiset.map_add, Multiset.prod_add]
  refine dvd_mul_of_dvd_left ?_ _
  have key : ∀ W : Multiset ℂ, (W.map fun ζ ↦ C (u - ζ)⁻¹ * (X - C ζ)).prod =
      C (W.map fun ζ ↦ (u - ζ)⁻¹).prod * (W.map fun ζ ↦ X - C ζ).prod := by
    intro W
    induction W using Multiset.induction with
    | empty => simp
    | cons a W ih => simp only [Multiset.map_cons, Multiset.prod_cons, ih, C_mul]; ring
  rw [key]
  exact dvd_mul_left _ _

section Bounds

variable {A : ℂ[X]} {n : ℕ} {u : ℝ} {Z : Multiset ℂ}

theorem eval_annApprox (A : ℂ[X]) (n : ℕ) (u : ℂ) (Z : Multiset ℂ) (NT : ℕ) (x : ℂ) :
    (annApprox A n u Z NT).eval x = (normRootPoly u Z).eval x * ∑ j ∈ range (NT + 1),
      rationalCoeff (annNum A n u) (annDen A n u Z) j * (x - u) ^ j := by
  simp [annApprox, eval_finsetSum]

/-- The bounds on the disk `|x| ≤ 15.5u`: `|Q| ≤ 20^{B_Q}` and
`|G_A| ≤ H_A 60^{B_Q} 34^{N_T+1}`. -/
theorem norm_annApprox_le (hu : 0 < u) (hZ : ∀ ζ ∈ Z, 7 / 8 * u ≤ ‖(u : ℂ) - ζ‖)
    (NT : ℕ) {x : ℂ} (hx : ‖x‖ ≤ 31 / 2 * u)
    (hZ20 : ∀ ζ ∈ Z, ‖x - ζ‖ ≤ 20 * ‖(u : ℂ) - ζ‖) :
    ‖(normRootPoly u Z).eval x‖ ≤ 20 ^ Multiset.card Z ∧
      ‖(annApprox A n u Z NT).eval x‖ ≤
        coeffL1Norm A * 60 ^ Multiset.card Z * 34 ^ (NT + 1) := by
  have hQ : ‖(normRootPoly u Z).eval x‖ ≤ 20 ^ Multiset.card Z := by
    refine norm_eval_normRootPoly_le (by norm_num) fun ζ hζ ↦ ?_
    have hpos : 0 < ‖(u : ℂ) - ζ‖ := lt_of_lt_of_le (by positivity) (hZ ζ hζ)
    rw [div_le_iff₀ hpos]; exact hZ20 ζ hζ
  refine ⟨hQ, ?_⟩
  have hxu : ‖x - u‖ ≤ 33 / 2 * u := (norm_sub_le _ _).trans (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]; linarith)
  set B : ℝ := coeffL1Norm A * 3 ^ Multiset.card Z with hB
  have hB0 : 0 ≤ B := by positivity [coeffL1Norm_nonneg A]
  have hS : ‖∑ j ∈ range (NT + 1), rationalCoeff (annNum A n u) (annDen A n u Z) j *
      (x - u) ^ j‖ ≤ B * ∑ j ∈ range (NT + 1), (33 : ℝ) ^ j := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, norm_pow]
    have h1 := norm_annCoeff_le (A := A) (n := n) hu hZ j
    have h2 : ‖x - u‖ ^ j ≤ (33 / 2 * u) ^ j := pow_le_pow_left₀ (norm_nonneg _) hxu j
    calc _ ≤ B * (2 / u) ^ j * (33 / 2 * u) ^ j := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = B * 33 ^ j := by rw [mul_assoc, ← mul_pow]; congr 2; field_simp
  have hgeom : ∑ j ∈ range (NT + 1), (33 : ℝ) ^ j ≤ 34 ^ (NT + 1) := by
    rw [geom_sum_eq (by norm_num)]
    have : (33 : ℝ) ^ (NT + 1) ≤ 34 ^ (NT + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h0 : (0 : ℝ) ≤ 33 ^ (NT + 1) := by positivity
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  rw [eval_annApprox, norm_mul]
  calc ‖(normRootPoly u Z).eval x‖ * ‖∑ j ∈ range (NT + 1),
        rationalCoeff (annNum A n u) (annDen A n u Z) j * (x - u) ^ j‖
      ≤ 20 ^ Multiset.card Z * (B * 34 ^ (NT + 1)) :=
        mul_le_mul hQ (hS.trans (mul_le_mul_of_nonneg_left hgeom hB0)) (norm_nonneg _)
          (by positivity)
    _ = coeffL1Norm A * 60 ^ Multiset.card Z * 34 ^ (NT + 1) := by
        rw [hB, show (60 : ℝ) = 20 * 3 by norm_num, mul_pow]; ring

theorem natDegree_annApprox_le (A : ℂ[X]) (n : ℕ) (u : ℂ) (Z : Multiset ℂ) (NT : ℕ) :
    (annApprox A n u Z NT).natDegree ≤ Multiset.card Z + NT := by
  rw [annApprox]
  refine natDegree_mul_le.trans (add_le_add (natDegree_normRootPoly_le u Z) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_pow_le.trans ?_
  have := natDegree_X_sub_C_le (R := ℂ) u
  have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
  nlinarith

theorem prod_X_sub_C_dvd_annApprox {A : ℂ[X]} {n : ℕ} {u : ℂ} {Z Z' : Multiset ℂ} (NT : ℕ)
    (hZ' : Z' ≤ Z) : (Z'.map fun ζ ↦ X - C ζ).prod ∣ annApprox A n u Z NT :=
  (prod_X_sub_C_dvd_normRootPoly hZ').trans (dvd_mul_right _ _)

end Bounds

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

variable {W : WorkingBlock C} {η : ℝ}

/-- Step 4 of Theorem `thm:endpoint-comparison`: the opposite end. -/
theorem endpoint_step4__sol (F : FilterData C W η) (A : ShortAnnihilator C) {m : ℕ} (hm1 : 1 ≤ m)
    (ht1 : 1 ≤ W.t) (hnb : W.t ≤ n / 2) (hu128 : ((n - 2 * W.t : ℕ) : ℝ) ≤ n / 128)
    (hu1 : 1 ≤ n - 2 * W.t)
    (hmn : (m : ℝ) * (n + 1) ≤ 2 * ((n - 2 * W.t : ℕ) : ℝ) ^ 2) {Z : Multiset ℂ}
    (hZ1 : ∀ ζ ∈ Z, 7 / 8 * ((n - 2 * W.t : ℕ) : ℝ) ≤ ‖((((n - 2 * W.t : ℕ) : ℝ)) : ℂ) - ζ‖)
    (hZ20 : ∀ ζ ∈ Z, ∀ x : ℂ, ‖x‖ ≤ 31 / 2 * ((n - 2 * W.t : ℕ) : ℝ) →
      ‖x - ζ‖ ≤ 20 * ‖((((n - 2 * W.t : ℕ) : ℝ)) : ℂ) - ζ‖)
    (hrep : Multiset.replicate (4 * m) (-((((n - 2 * W.t : ℕ) : ℝ)) : ℂ)) ≤ Z)
    {fA : ℂ[X]} (hfA : binTransform n fA =
      annApprox A.Ac n ((n - 2 * W.t : ℕ) : ℝ) Z (16 * m) *
        binTransform n (endpointTest m W.qt ((n - 2 * W.t : ℕ) : ℝ)))
    (hD : ((Multiset.card Z + 16 * m + m : ℕ) : ℝ) ≤
      (15 * ((n - 2 * W.t : ℕ) : ℝ)) ^ 2 / (2 * n)) :
    ‖∑ k ∈ Ico (n / 2 + 1) (n + 1), (testGF n fA).coeff k * F.E k‖ ≤
      (n + 1) * n.choose W.t *
        ((coeffL1Norm A.Ac * 60 ^ Multiset.card Z * 34 ^ (16 * m + 1) *
            endVH m W.qt ((n - 2 * W.t : ℕ) : ℝ)) *
          ((((2 * m : ℕ) : ℝ) / (((n - 2 * W.t : ℕ) : ℝ) ^ 2 / (4 * n))) ^ (2 * m) +
            Real.exp (-(((n - 2 * W.t : ℕ) : ℝ) ^ 2 / (4 * n))) +
            Real.exp (-(50 * n * (((n - 2 * W.t : ℕ) : ℝ) / n) ^ 2)))) *
      (∑ k ∈ Icc (n - W.t) n, W.qt ^ (k - (n - W.t)) * ‖F.E k‖ +
        ∑ k ∈ Ioo W.t (n - W.t), W.qt⁻¹ ^ (n - W.t - k) * ‖F.E k‖) := by
  have h2t := W.two_t_lt
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set u : ℝ := ((n - 2 * W.t : ℕ) : ℝ) with hu
  have hu0 : (1 : ℝ) ≤ u := by rw [hu]; exact_mod_cast hu1
  have htn : (W.t : ℝ) < n - W.t := by
    have : (2 * W.t : ℝ) < n := by exact_mod_cast h2t
    linarith
  have hq0 : 0 < W.qt := div_pos (by exact_mod_cast ht1) (by linarith)
  have hq1 : W.qt < 1 := (div_lt_one (by linarith)).mpr htn
  set f := endpointTest m W.qt u with hf
  set H := binTransform n f with hH
  set G := annApprox A.Ac n u Z (16 * m) with hG
  set HA := coeffL1Norm A.Ac with hHA
  have hHA0 : 0 ≤ HA := coeffL1Norm_nonneg _
  set VH := endVH m W.qt u with hVH
  have hHb : ∀ x : ℂ, ‖x‖ ≤ 16 * u → ‖H.eval x‖ ≤ VH := fun x hx ↦
    norm_binTransform_endpointTest_le hm1 hq0 hq1 h2t hu0 hmn (by linarith) hx
  have hVH0 : 0 ≤ VH := (norm_nonneg _).trans (hHb 0 (by simp; linarith))
  set M0 := HA * 60 ^ Multiset.card Z * 34 ^ (16 * m + 1) * VH with hM0
  have hupos : 0 < u := by linarith
  have hGH : ∀ x : ℂ, ‖x‖ ≤ 15 * u → ‖(G * H).eval x‖ ≤ M0 := by
    intro x hx
    rw [eval_mul, norm_mul, hM0]
    exact mul_le_mul (norm_annApprox_le hupos hZ1 (16 * m) (by linarith)
      (fun ζ hζ ↦ hZ20 ζ hζ x (by linarith))).2 (hHb x (by linarith)) (norm_nonneg _)
      (by positivity)
  have hdGH : (G * H).natDegree ≤ Multiset.card Z + 16 * m + m := by
    refine natDegree_mul_le.trans ?_
    have h1 : G.natDegree ≤ Multiset.card Z + 16 * m := natDegree_annApprox_le A.Ac n u Z (16 * m)
    have h2 : H.natDegree ≤ m := by
      rw [hH, natDegree_binTransform hn ((natDegree_endpointTest_le _ _ _).trans (by
        have : (m : ℝ) ≤ n := by nlinarith
        exact_mod_cast this))]
      exact natDegree_endpointTest_le _ _ _
    omega
  have hdvd : (X + Polynomial.C (u : ℂ)) ^ (4 * m) ∣ G * H := by
    have h := prod_X_sub_C_dvd_annApprox (A := A.Ac) (n := n) (u := (u : ℂ)) (16 * m) hrep
    rw [Multiset.map_replicate, Multiset.prod_replicate, C_neg, sub_neg_eq_add] at h
    exact h.trans (dvd_mul_right _ _)
  have hcirc := step4_circle ht1 h2t hu128 (G := G) (H := H) (fA := fA) hfA (D := _)
    (β := 4 * m) (k := 2 * m) (by ring) hGH hdvd hdGH hD hu1
  have hΦ : 0 ≤ M0 * ((((2 * m : ℕ) : ℝ) / (u ^ 2 / (4 * n))) ^ (2 * m) +
      Real.exp (-(u ^ 2 / (4 * n))) + Real.exp (-(50 * n * (u / n) ^ 2))) := by positivity
  refine far_end_sum_bound ht1 h2t hnb hΦ fun z hz ↦ (hcirc z hz).trans (le_of_eq ?_)
  ring

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.endpoint_step4__sol := @SymBoolFunc.endpoint_step4__sol
