-- Prove2me | solution 1 for UnstructuredDemand.case2_score_expansion_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:41:49.153572+00:00
-- url     : https://prove2.me/submissions/2fbbdd05-33a1-4371-924c-00dea3ea3201

import Definitions.hex_b6.hex_a0.Def_UnstructuredDemand_Case2
import Theorems.hex_3f.hex_23.Thm_UnstructuredDemand_local_ulln

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

-- ===== Solutions/P7/Pos1D.lean =====


open Set Filter Topology

namespace UnstructuredDemand.P7

/-- One-dimensional positivity propagation: if finitely many functions start positive
and satisfy `|φ_k'| ≤ L φ_k` as long as they are all positive, they stay positive. -/
lemma pos_propagation {K : Type*} [Fintype K] (φ φ' : K → ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hderiv : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (φ k) (φ' k t) t)
    (h0 : ∀ k, 0 < φ k 0)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, (∀ k, 0 < φ k t) → ∀ k, |φ' k t| ≤ L * φ k t) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, 0 < φ k t := by
  by_contra hcon
  push_neg at hcon
  set A : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ ∃ k, φ k t ≤ 0} with hA
  have hAne : A.Nonempty := by
    obtain ⟨t, ht, k, hk⟩ := hcon
    exact ⟨t, ht, k, hk⟩
  have hcont : ∀ k, ContinuousOn (φ k) (Icc (0 : ℝ) 1) :=
    fun k t ht => (hderiv k t ht).continuousAt.continuousWithinAt
  have hAclosed : IsClosed A := by
    have : A = ⋃ k, (Icc (0 : ℝ) 1 ∩ φ k ⁻¹' Iic 0) := by
      ext t; simp [hA, Set.mem_iUnion]
    rw [this]
    exact isClosed_iUnion_of_finite fun k =>
      (hcont k).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hAbdd : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
  set ts := sInf A with hts
  have hts_mem : ts ∈ A := hAclosed.csInf_mem hAne hAbdd
  obtain ⟨hts_I, k0, hk0⟩ := hts_mem
  -- before `ts`, everything is positive
  have hpos_before : ∀ t ∈ Icc (0 : ℝ) 1, t < ts → ∀ k, 0 < φ k t := by
    intro t ht hlt k
    by_contra hk
    push_neg at hk
    exact absurd (csInf_le hAbdd ⟨ht, k, hk⟩) (not_le.2 hlt)
  have hts_pos : 0 < ts := by
    rcases eq_or_lt_of_le hts_I.1 with h | h
    · exfalso; rw [← h] at hk0; exact absurd (h0 k0) (not_lt.2 hk0)
    · exact h
  -- monotonicity of `φ k t * exp (L t)` on `[0, ts]`
  have hmono : ∀ k, φ k 0 ≤ φ k ts * Real.exp (L * ts) := by
    intro k
    set ψ : ℝ → ℝ := fun t => φ k t * Real.exp (L * t)
    have hsub : Icc (0 : ℝ) ts ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hts_I.2
    have hψd : ∀ t ∈ Icc (0 : ℝ) ts, HasDerivAt ψ
        (φ' k t * Real.exp (L * t) + φ k t * (Real.exp (L * t) * L)) t := by
      intro t ht
      have h1 := hderiv k t (hsub ht)
      have h2 : HasDerivAt (fun t => Real.exp (L * t)) (Real.exp (L * t) * L) t := by
        have := ((hasDerivAt_id t).const_mul L).exp
        simpa [mul_comm] using this
      exact h1.mul h2
    have hmon : MonotoneOn ψ (Icc (0 : ℝ) ts) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ts)
        (fun t ht => (hψd t ht).continuousAt.continuousWithinAt) ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact (hψd t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hψd t (Ioo_subset_Icc_self ht)).deriv]
        have htI : t ∈ Icc (0 : ℝ) 1 := hsub (Ioo_subset_Icc_self ht)
        have hp := hpos_before t htI ht.2
        have hb := hbound t htI hp k
        have hE := Real.exp_pos (L * t)
        have : -(L * φ k t) ≤ φ' k t := by
          have := neg_abs_le (φ' k t); linarith
        nlinarith
    have := hmon ⟨le_rfl, hts_pos.le⟩ ⟨hts_pos.le, le_rfl⟩ hts_pos.le
    simpa [ψ] using this
  have := hmono k0
  have hE := Real.exp_pos (L * ts)
  have h00 := h0 k0
  nlinarith

end UnstructuredDemand.P7

-- ===== Solutions/P7/C2Alg.lean =====


open Filter Topology Set

namespace UnstructuredDemand.P7

variable {d J : ℕ}

/-- Inside coordinates of a vector indexed by `Fin (J+1)` (the last one is outside). -/
def sIn (σ : Vec (J + 1)) : Vec J := fun j => σ j.castSucc

/-- The covariance `diag(σ) - σσ'` of the inside choices. -/
noncomputable def Vof (σ : Vec (J + 1)) : Mat J J :=
  Matrix.diagonal (sIn σ) - outer (sIn σ) (sIn σ)

lemma sum_split (σ : Vec (J + 1)) : ∑ k, σ k = ∑ j, sIn σ j + σ (Fin.last J) := by
  rw [Fin.sum_univ_castSucc]; rfl

lemma quad_Vof (σ : Vec (J + 1)) (x : Vec J) :
    dotProduct x (Matrix.mulVec (Vof σ) x) =
      ∑ j, sIn σ j * x j ^ 2 - (∑ j, sIn σ j * x j) ^ 2 := by
  simp only [Vof, Matrix.sub_mulVec, dotProduct_sub, Matrix.mulVec_diagonal]
  have h2 : dotProduct x (Matrix.mulVec (outer (sIn σ) (sIn σ)) x) =
      (∑ j, sIn σ j * x j) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, outer, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h2]
  congr 1
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_diagonal]
  ring

lemma isUnit_Vof (σ : Vec (J + 1)) (hpos : ∀ k, 0 < σ k) (hsum : ∑ k, σ k = 1) :
    IsUnit (Vof σ) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have hlin : ∀ x y : Vec J, Matrix.mulVec (Vof σ) x - Matrix.mulVec (Vof σ) y =
      Matrix.mulVec (Vof σ) (x - y) := fun x y => (Matrix.mulVec_sub _ _ _).symm
  intro x y hxy
  by_contra hne
  have hz : x - y ≠ 0 := sub_ne_zero.2 hne
  set z := x - y
  have hVz : Matrix.mulVec (Vof σ) z = 0 := by rw [← hlin, hxy, sub_self]
  have hq := quad_Vof σ z
  rw [hVz, dotProduct_zero] at hq
  -- Cauchy–Schwarz
  have hsIn : ∀ j, 0 < sIn σ j := fun j => hpos _
  have hS : ∑ j, sIn σ j = 1 - σ (Fin.last J) := by
    have := sum_split σ; linarith
  have hcs : (∑ j, sIn σ j * z j) ^ 2 ≤ (∑ j, sIn σ j) * ∑ j, sIn σ j * z j ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (sIn σ j))
      (fun j => Real.sqrt (sIn σ j) * z j)
    have e1 : ∀ j, Real.sqrt (sIn σ j) * (Real.sqrt (sIn σ j) * z j) = sIn σ j * z j := by
      intro j; rw [← mul_assoc, Real.mul_self_sqrt (hsIn j).le]
    have e2 : ∀ j, Real.sqrt (sIn σ j) ^ 2 = sIn σ j := fun j => Real.sq_sqrt (hsIn j).le
    have e3 : ∀ j, (Real.sqrt (sIn σ j) * z j) ^ 2 = sIn σ j * z j ^ 2 := by
      intro j; rw [mul_pow, e2]
    simpa only [e1, e2, e3] using this
  have hpz : 0 < ∑ j, sIn σ j * z j ^ 2 := by
    obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
      by_contra h; push_neg at h; exact hz (funext h)
    refine lt_of_lt_of_le (mul_pos (hsIn j) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj)))) ?_
    exact Finset.single_le_sum (f := fun i => sIn σ i * z i ^ 2)
      (fun i _ => mul_nonneg (hsIn i).le (sq_nonneg _)) (Finset.mem_univ j)
  have hlast := hpos (Fin.last J)
  rw [hS] at hcs
  nlinarith

lemma W_mul_Vof_apply (W : Mat d J) (σ : Vec (J + 1)) (a : Fin d) (j : Fin J) :
    (W * Vof σ) a j = sIn σ j * (W a j - Matrix.mulVec W (sIn σ) a) := by
  simp only [Matrix.mul_apply, Vof, Matrix.sub_apply, Matrix.diagonal_apply, outer,
    Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun x _ => by ring

lemma WV_of_unit (Jm : Mat J d) (σ : Vec (J + 1)) (hV : IsUnit (Vof σ)) :
    Jm.transpose * (Vof σ)⁻¹ * Vof σ = Jm.transpose := by
  have hdet : IsUnit (Vof σ).det := (Matrix.isUnit_iff_isUnit_det _).1 hV
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- `W V = Jᵀ` gives `∂_a σ_j = σ_j (W_{aj} - (W σ)_a)`. -/
lemma grad_inside (Jm : Mat J d) (W : Mat d J) (σ : Vec (J + 1))
    (hWV : W * Vof σ = Jm.transpose) (a : Fin d) (j : Fin J) :
    Jm j a = sIn σ j * (W a j - Matrix.mulVec W (sIn σ) a) := by
  have := congrFun (congrFun hWV a) j
  rw [Matrix.transpose_apply, W_mul_Vof_apply] at this
  exact this.symm

lemma mulVec_eq_sum (W : Mat d J) (v : Vec J) (a : Fin d) :
    Matrix.mulVec W v a = ∑ j, v j * W a j := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The outside-option gradient: `∂_a σ_0 = -σ_0 (W σ)_a`. -/
lemma grad_outside (Jm : Mat J d) (W : Mat d J) (σ : Vec (J + 1))
    (hWV : W * Vof σ = Jm.transpose)
    (hsum : ∑ k, σ k = 1) (a : Fin d) (gl : ℝ) (hgl : ∑ j, Jm j a + gl = 0) :
    gl = -(σ (Fin.last J) * Matrix.mulVec W (sIn σ) a) := by
  have hS : ∑ j, sIn σ j = 1 - σ (Fin.last J) := by have := sum_split σ; linarith
  have h1 : ∑ j, Jm j a = ∑ j, sIn σ j * W a j - (∑ j, sIn σ j) *
      Matrix.mulVec W (sIn σ) a := by
    rw [Finset.sum_congr rfl fun j _ => grad_inside Jm W σ hWV a j]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [h1, hS, ← mulVec_eq_sum] at hgl
  linarith

/-- The likelihood score `Σ_k (c_k/σ_k) ∇σ_k` equals `W (c_in - σ_in)`. -/
lemma score_identity (Jm : Mat J d) (W : Mat d J) (σ : Vec (J + 1))
    (hWV : W * Vof σ = Jm.transpose)
    (hpos : ∀ k, σ k ≠ 0) (c : Vec (J + 1)) (hc : ∑ k, c k = 1)
    (grad : Fin (J + 1) → Vec d) (hin : ∀ j a, grad j.castSucc a = Jm j a)
    (hout : ∀ a, grad (Fin.last J) a = -(σ (Fin.last J) * Matrix.mulVec W (sIn σ) a)) :
    (∑ k, (c k / σ k) • grad k) = Matrix.mulVec W (sIn c - sIn σ) := by
  funext a
  rw [Finset.sum_apply, Fin.sum_univ_castSucc]
  simp only [Pi.smul_apply, smul_eq_mul, hin, hout]
  have hc' : ∑ j, sIn c j + c (Fin.last J) = 1 := by have := sum_split c; linarith
  have e1 : ∀ j : Fin J, c j.castSucc / σ j.castSucc * Jm j a
      = sIn c j * (W a j - Matrix.mulVec W (sIn σ) a) := by
    intro j
    rw [grad_inside Jm W σ hWV a j]
    simp only [sIn]
    field_simp [hpos j.castSucc]
  rw [Finset.sum_congr rfl fun j _ => e1 j]
  have e2 : c (Fin.last J) / σ (Fin.last J) * -(σ (Fin.last J) * Matrix.mulVec W (sIn σ) a) =
      -(c (Fin.last J) * Matrix.mulVec W (sIn σ) a) := by
    field_simp [hpos (Fin.last J)]
  rw [e2]
  have e3 : ∑ j, sIn c j * (W a j - Matrix.mulVec W (sIn σ) a) =
      ∑ j, sIn c j * W a j - (∑ j, sIn c j) * Matrix.mulVec W (sIn σ) a := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [e3]
  have e4 : Matrix.mulVec W (sIn c - sIn σ) a = ∑ j, sIn c j * W a j -
      Matrix.mulVec W (sIn σ) a := by
    rw [Matrix.mulVec_sub, Pi.sub_apply, mulVec_eq_sum]
  rw [e4]
  have : ∑ j, sIn c j = 1 - c (Fin.last J) := by linarith
  rw [this]
  ring

end UnstructuredDemand.P7

-- ===== Solutions/P7/C2Calc.lean =====


open Filter Topology Set

namespace UnstructuredDemand.P7

variable {d J : ℕ}

/-- The inside-coordinate projection as a continuous linear map. -/
noncomputable def sInL (J : ℕ) : Vec (J + 1) →L[ℝ] Vec J :=
  ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (J + 1) => ℝ) j.castSucc)

lemma sInL_apply (σ : Vec (J + 1)) : sInL J σ = sIn σ := rfl

lemma jacobian_sIn (σ : Vec d → Vec (J + 1)) (g : Vec d) (hd : DifferentiableAt ℝ σ g)
    (j : Fin J) (a : Fin d) :
    jacobian (fun g => sIn (σ g)) g j a = fderiv ℝ σ g (Pi.single a 1) j.castSucc := by
  have h : HasFDerivAt (fun g => sIn (σ g)) ((sInL J).comp (fderiv ℝ σ g)) g :=
    (sInL J).hasFDerivAt.comp g hd.hasFDerivAt
  unfold jacobian
  rw [h.fderiv]
  rfl

lemma fderiv_component (σ : Vec d → Vec (J + 1)) (g : Vec d) (hd : DifferentiableAt ℝ σ g)
    (k : Fin (J + 1)) (v : Vec d) :
    fderiv ℝ (fun g => σ g k) g v = fderiv ℝ σ g v k := by
  have h : HasFDerivAt (fun g => σ g k)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (J + 1) => ℝ) k).comp
        (fderiv ℝ σ g)) g :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (J + 1) => ℝ) k).hasFDerivAt.comp g
      hd.hasFDerivAt
  rw [h.fderiv]
  rfl

lemma gradient_component (σ : Vec d → Vec (J + 1)) (g : Vec d) (hd : DifferentiableAt ℝ σ g)
    (k : Fin (J + 1)) (a : Fin d) :
    gradient (fun g => σ g k) g a = fderiv ℝ σ g (Pi.single a 1) k := by
  unfold gradient
  exact fderiv_component σ g hd k _

lemma fderiv_sum_zero (σ : Vec d → Vec (J + 1)) (B : Set (Vec d)) (hBo : IsOpen B)
    (hsum : ∀ g ∈ B, ∑ k, σ g k = 1) (g : Vec d) (hg : g ∈ B) (hd : DifferentiableAt ℝ σ g)
    (v : Vec d) : ∑ k, fderiv ℝ σ g v k = 0 := by
  set L : Vec (J + 1) →L[ℝ] ℝ := ∑ k, ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (J + 1) => ℝ) k
  have hL : ∀ x, L x = ∑ k, x k := by
    intro x; simp [L, ContinuousLinearMap.sum_apply]
  have h1 : HasFDerivAt (fun g => L (σ g)) (L.comp (fderiv ℝ σ g)) g :=
    L.hasFDerivAt.comp g hd.hasFDerivAt
  have h2 : HasFDerivAt (fun g => L (σ g)) (0 : Vec d →L[ℝ] ℝ) g := by
    refine (hasFDerivAt_const (1 : ℝ) g).congr_of_eventuallyEq ?_
    filter_upwards [hBo.mem_nhds hg] with x hx
    rw [hL]; exact hsum x hx
  have := congrArg (fun T : Vec d →L[ℝ] ℝ => T v) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply, hL] at this
  exact this

lemma fderiv_expand (T : Vec d →L[ℝ] Vec (J + 1)) (v : Vec d) (k : Fin (J + 1)) :
    T v k = ∑ a, v a * T (Pi.single a 1) k := by
  have hv : v = ∑ a, v a • (Pi.single a 1 : Vec d) := by
    funext b; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul, Finset.sum_apply]

/-- **Positivity on a convex neighbourhood.** If the choice probabilities are
differentiable, sum to one, are positive at `γ0`, and the weighted Jacobian
`W = σ̇' V⁻¹` stays bounded on a convex open set `B`, then they stay positive on `B`. -/
lemma pos_on_convex (σ : Vec d → Vec (J + 1)) (B : Set (Vec d)) (hBo : IsOpen B)
    (hBc : Convex ℝ B) (γ0 : Vec d) (h0B : γ0 ∈ B)
    (hdiff : ∀ g ∈ B, DifferentiableAt ℝ σ g) (hsum : ∀ g ∈ B, ∑ k, σ g k = 1)
    (hpos0 : ∀ k, 0 < σ γ0 k) (Wb : ℝ)
    (hW : ∀ g ∈ B, ∀ a j, |((jacobian (fun g => sIn (σ g)) g).transpose *
      (Vof (σ g))⁻¹) a j| ≤ Wb) :
    ∀ g ∈ B, ∀ k, 0 < σ g k := by
  intro g hg
  set v := g - γ0
  set c : ℝ → Vec d := fun t => γ0 + t • v
  have hcB : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ B := fun t ht => hBc.add_smul_sub_mem h0B hg ht
  have hc_deriv : ∀ t, HasDerivAt c v t := by
    intro t
    have h := ((hasDerivAt_id t).smul_const v).const_add γ0
    simp only [one_smul, id] at h
    exact h
  set L : ℝ := 2 * d * |Wb| * ‖v‖
  have hL : 0 ≤ L := by positivity
  have key := pos_propagation (fun k t => σ (c t) k) (fun k t => fderiv ℝ σ (c t) v k) L hL
    (fun k t ht => by
      have h := (hdiff (c t) (hcB t ht)).hasFDerivAt.comp_hasDerivAt t (hc_deriv t)
      exact (hasDerivAt_pi.1 h) k)
    (fun k => by simpa [c] using hpos0 k)
    (fun t ht hpos k => by
      set s := σ (c t)
      have hd := hdiff (c t) (hcB t ht)
      set Jm := jacobian (fun g => sIn (σ g)) (c t)
      set W := Jm.transpose * (Vof s)⁻¹
      have hV := isUnit_Vof s hpos (hsum _ (hcB t ht))
      have hWV : W * Vof s = Jm.transpose := WV_of_unit Jm s hV
      have hWb : ∀ a j, |W a j| ≤ |Wb| := fun a j => (hW (c t) (hcB t ht) a j).trans (le_abs_self _)
      have hsIn_le : ∑ l, sIn s l ≤ 1 := by
        have := sum_split s; have := hsum _ (hcB t ht); have := hpos (Fin.last J); linarith
      have hu : ∀ a, |Matrix.mulVec W (sIn s) a| ≤ |Wb| := by
        intro a
        rw [mulVec_eq_sum]
        calc |∑ l, sIn s l * W a l| ≤ ∑ l, |sIn s l * W a l| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ l, sIn s l * |Wb| := Finset.sum_le_sum fun l _ => by
              rw [abs_mul, abs_of_pos (show (0:ℝ) < sIn s l from hpos _)]
              exact mul_le_mul_of_nonneg_left (hWb a l) (hpos _).le
          _ = (∑ l, sIn s l) * |Wb| := by rw [Finset.sum_mul]
          _ ≤ 1 * |Wb| := mul_le_mul_of_nonneg_right hsIn_le (abs_nonneg _)
          _ = |Wb| := one_mul _
      -- componentwise gradient bound
      have hgrad : ∀ a, |fderiv ℝ σ (c t) (Pi.single a 1) k| ≤ 2 * |Wb| * s k := by
        intro a
        induction k using Fin.lastCases with
        | last =>
          have hsum0 := fderiv_sum_zero σ B hBo hsum (c t) (hcB t ht) hd (Pi.single a 1)
          rw [Fin.sum_univ_castSucc] at hsum0
          have hJ : ∀ j, Jm j a = fderiv ℝ σ (c t) (Pi.single a 1) j.castSucc :=
            fun j => jacobian_sIn σ (c t) hd j a
          have hgl := grad_outside Jm W s hWV (hsum _ (hcB t ht)) a
            (fderiv ℝ σ (c t) (Pi.single a 1) (Fin.last J))
            (by simpa only [hJ] using hsum0)
          rw [hgl, abs_neg, abs_mul, abs_of_pos (hpos _)]
          have := hu a
          have hp := hpos (Fin.last J)
          nlinarith [abs_nonneg Wb]
        | cast j =>
          rw [show fderiv ℝ σ (c t) (Pi.single a 1) j.castSucc = Jm j a from
            (jacobian_sIn σ (c t) hd j a).symm, grad_inside Jm W s hWV a j, abs_mul,
            abs_of_pos (show (0:ℝ) < sIn s j from hpos _)]
          have h1 : |W a j - Matrix.mulVec W (sIn s) a| ≤ 2 * |Wb| := by
            have := abs_sub (W a j) (Matrix.mulVec W (sIn s) a)
            linarith [hWb a j, hu a]
          have hp : 0 < sIn s j := hpos _
          calc sIn s j * |W a j - Matrix.mulVec W (sIn s) a| ≤ sIn s j * (2 * |Wb|) :=
                mul_le_mul_of_nonneg_left h1 hp.le
            _ = 2 * |Wb| * s j.castSucc := by simp only [sIn]; ring
      show |fderiv ℝ σ (c t) v k| ≤ L * σ (c t) k
      rw [fderiv_expand]
      have hva : ∀ a, |v a| ≤ ‖v‖ := fun a => by
        have := norm_le_pi_norm v a; rwa [Real.norm_eq_abs] at this
      calc |∑ a, v a * fderiv ℝ σ (c t) (Pi.single a 1) k|
          ≤ ∑ a, |v a * fderiv ℝ σ (c t) (Pi.single a 1) k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : Fin d, ‖v‖ * (2 * |Wb| * s k) := Finset.sum_le_sum fun a _ => by
            rw [abs_mul]
            exact mul_le_mul (hva a) (hgrad a) (abs_nonneg _) (norm_nonneg _)
        _ = L * σ (c t) k := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, L, s]
            ring)
  have := key 1 ⟨zero_le_one, le_rfl⟩
  intro k
  simpa [c, v] using this k

end UnstructuredDemand.P7

-- ===== Solutions/P7/DQ.lean =====


open Filter Topology MeasureTheory

namespace UnstructuredDemand.P7

variable {X : Type*} [MeasurableSpace X] {d : ℕ}

/-- The `k`-th point on the ray from `g` in direction `e_l`. -/
noncomputable def stepv (g : Vec d) (l : Fin d) (k : ℕ) : Vec d :=
  g + ((k : ℝ) + 1)⁻¹ • (Pi.single l 1 : Vec d)

open Classical in
/-- Difference-quotient surrogate of the directional derivative `∂_l f(g, x)`; it is
measurable in `x` whenever every `f g'` (`g' ∈ N`) is. -/
noncomputable def dq (N : Set (Vec d)) (f : Vec d → X → ℝ) (g : Vec d) (l : Fin d) (x : X) : ℝ :=
  limsup (fun k : ℕ => if stepv g l k ∈ N then
    ((k : ℝ) + 1) * (f (stepv g l k) x - f g x) else 0) atTop

lemma measurable_dq (N : Set (Vec d)) (f : Vec d → X → ℝ) (hf : ∀ g ∈ N, Measurable (f g))
    (g : Vec d) (hg : g ∈ N) (l : Fin d) : Measurable (dq N f g l) := by
  classical
  refine Measurable.limsup (fun k => ?_)
  split_ifs with h
  · exact measurable_const.mul ((hf _ h).sub (hf g hg))
  · exact measurable_const

lemma tendsto_stepv (g : Vec d) (l : Fin d) : Tendsto (stepv g l) atTop (𝓝 g) := by
  have h : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [one_div] using this
  have := (h.smul_const (Pi.single l 1 : Vec d)).const_add g
  unfold stepv
  simpa using this

lemma dq_eq (N : Set (Vec d)) (hN : IsOpen N) (f : Vec d → X → ℝ) (g : Vec d) (hg : g ∈ N)
    (l : Fin d) (x : X) (hd : DifferentiableAt ℝ (fun g' => f g' x) g) :
    dq N f g l x = fderiv ℝ (fun g' => f g' x) g (Pi.single l 1) := by
  classical
  set v : Vec d := Pi.single l 1
  have hh : HasDerivAt (fun t : ℝ => f (g + t • v) x) (fderiv ℝ (fun g' => f g' x) g v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => g + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add g
    have h2 : HasFDerivAt (fun g' => f g' x) (fderiv ℝ (fun g' => f g' x) g) (g + (0:ℝ) • v) := by
      simpa using hd.hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  have hslope := hh.tendsto_slope_zero
  have ht : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [one_div] using this
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; positivity
  have hcomp := hslope.comp ht
  have hev : ∀ᶠ k in atTop, stepv g l k ∈ N := (tendsto_stepv g l) (hN.mem_nhds hg)
  apply Tendsto.limsup_eq
  refine hcomp.congr' ?_
  filter_upwards [hev] with k hk
  rw [if_pos hk]
  simp only [Function.comp_apply, zero_smul, add_zero, zero_add, smul_eq_mul, inv_inv, stepv, v]

end UnstructuredDemand.P7

-- ===== Solutions/P7/C2Defs.lean =====


open Filter Topology Set MeasureTheory

namespace UnstructuredDemand.P7

variable {d J dObs : ℕ}

/-! ### Per-observation objects built from the choice-probability functional `pFun` -/

/-- Jacobian of the inside choice probabilities. -/
noncomputable def Jf (pFun : Vec d → Vec dObs → Vec (J + 1)) (g : Vec d) (y : Vec dObs) : Mat J d :=
  jacobian (fun g => sIn (pFun g y)) g

/-- The weighted Jacobian `W = σ̇' V⁻¹`. -/
noncomputable def Wf (pFun : Vec d → Vec dObs → Vec (J + 1)) (g : Vec d) (y : Vec dObs) : Mat d J :=
  (Jf pFun g y).transpose * (Vof (pFun g y))⁻¹

/-- The smooth score `W (c_in - σ_in)`. -/
noncomputable def sTil (pFun : Vec d → Vec dObs → Vec (J + 1)) (g : Vec d)
    (x : Vec dObs × Vec (J + 1)) : Vec d :=
  Matrix.mulVec (Wf pFun g x.1) (sIn x.2 - sIn (pFun g x.1))

/-! ### Measurable surrogates -/

/-- Surrogate Jacobian via difference quotients. -/
noncomputable def Jsur (N : Set (Vec d)) (pFun : Vec d → Vec dObs → Vec (J + 1)) (g : Vec d)
    (y : Vec dObs) : Mat J d :=
  fun j a => dq N (fun g y => pFun g y j.castSucc) g a y

noncomputable def Wsur (N : Set (Vec d)) (pFun : Vec d → Vec dObs → Vec (J + 1)) (g : Vec d)
    (y : Vec dObs) : Mat d J :=
  (Jsur N pFun g y).transpose * (Vof (pFun g y))⁻¹

noncomputable def sSur (N : Set (Vec d)) (pFun : Vec d → Vec dObs → Vec (J + 1)) (g : Vec d)
    (x : Vec dObs × Vec (J + 1)) : Vec d :=
  Matrix.mulVec (Wsur N pFun g x.1) (sIn x.2 - sIn (pFun g x.1))

noncomputable def DSsur (N : Set (Vec d)) (pFun : Vec d → Vec dObs → Vec (J + 1)) (g : Vec d)
    (x : Vec dObs × Vec (J + 1)) : Mat d d :=
  fun a b => dq N (fun g x => sSur N pFun g x a) g b x

/-- `Q = J' V⁻¹ J`, surrogate version. -/
noncomputable def Qsur (N : Set (Vec d)) (pFun : Vec d → Vec dObs → Vec (J + 1)) (g : Vec d)
    (y : Vec dObs) : Mat d d :=
  Wsur N pFun g y * Jsur N pFun g y

/-- `∂_b W_{aj}` surrogate. -/
noncomputable def DWsur (N : Set (Vec d)) (pFun : Vec d → Vec dObs → Vec (J + 1)) (g : Vec d)
    (y : Vec dObs) (a : Fin d) (j : Fin J) (b : Fin d) : ℝ :=
  dq N (fun g y => Wsur N pFun g y a j) g b y

/-! ### Measurability -/

section Meas
variable {Y : Type*} [MeasurableSpace Y]

lemma measurable_det_of {n : ℕ} (A : Y → Mat n n) (hA : ∀ i j, Measurable (fun y => A y i j)) :
    Measurable (fun y => (A y).det) := by
  have hA' : Measurable (fun y => (fun i j => A y i j : Fin n → Fin n → ℝ)) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => hA i j
  have hc : Continuous (fun M : Fin n → Fin n → ℝ => (Matrix.of M).det) :=
    Continuous.matrix_det continuous_id
  exact hc.measurable.comp hA'

lemma measurable_adj_of {n : ℕ} (A : Y → Mat n n) (hA : ∀ i j, Measurable (fun y => A y i j))
    (i j : Fin n) : Measurable (fun y => (A y).adjugate i j) := by
  have hA' : Measurable (fun y => (fun i j => A y i j : Fin n → Fin n → ℝ)) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => hA i j
  have hc : Continuous (fun M : Fin n → Fin n → ℝ => (Matrix.of M).adjugate i j) :=
    (continuous_apply_apply i j).comp (Continuous.matrix_adjugate continuous_id)
  exact hc.measurable.comp hA'

lemma measurable_inv_of {n : ℕ} (A : Y → Mat n n) (hA : ∀ i j, Measurable (fun y => A y i j))
    (i j : Fin n) : Measurable (fun y => (A y)⁻¹ i j) := by
  have : (fun y => (A y)⁻¹ i j) = fun y => ((A y).det)⁻¹ * (A y).adjugate i j := by
    funext y
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  rw [this]
  exact ((measurable_det_of A hA).inv).mul (measurable_adj_of A hA i j)

lemma measurable_mul_of {m n k : ℕ} (A : Y → Mat m n) (B : Y → Mat n k)
    (hA : ∀ i j, Measurable (fun y => A y i j)) (hB : ∀ i j, Measurable (fun y => B y i j))
    (i j) : Measurable (fun y => (A y * B y) i j) := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun l _ => (hA i l).mul (hB l j)

lemma measurable_mulVec_of {m n : ℕ} (A : Y → Mat m n) (v : Y → Vec n)
    (hA : ∀ i j, Measurable (fun y => A y i j)) (hv : ∀ j, Measurable (fun y => v y j))
    (i) : Measurable (fun y => Matrix.mulVec (A y) (v y) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun l _ => (hA i l).mul (hv l)

end Meas

section Surr
variable (N : Set (Vec d)) (pFun : Vec d → Vec dObs → Vec (J + 1))
  (hpm : ∀ g ∈ N, Measurable (pFun g))

include hpm

lemma meas_p (g : Vec d) (hg : g ∈ N) (k : Fin (J + 1)) : Measurable (fun y => pFun g y k) :=
  (measurable_pi_apply k).comp (hpm g hg)

lemma meas_Jsur (g : Vec d) (hg : g ∈ N) (j : Fin J) (a : Fin d) :
    Measurable (fun y => Jsur N pFun g y j a) :=
  measurable_dq N (fun g y => pFun g y j.castSucc) (fun g' hg' => meas_p N pFun hpm g' hg' _) g hg a

lemma meas_Vof (g : Vec d) (hg : g ∈ N) (i j : Fin J) :
    Measurable (fun y => Vof (pFun g y) i j) := by
  simp only [Vof, Matrix.sub_apply, Matrix.diagonal_apply, outer, sIn]
  refine Measurable.sub ?_ ((meas_p N pFun hpm g hg _).mul (meas_p N pFun hpm g hg _))
  split_ifs with h
  · exact meas_p N pFun hpm g hg _
  · exact measurable_const

lemma meas_Wsur (g : Vec d) (hg : g ∈ N) (a : Fin d) (j : Fin J) :
    Measurable (fun y => Wsur N pFun g y a j) :=
  measurable_mul_of _ _ (fun i j => meas_Jsur N pFun hpm g hg j i)
    (measurable_inv_of _ (meas_Vof N pFun hpm g hg)) a j

lemma meas_Qsur (g : Vec d) (hg : g ∈ N) (a b : Fin d) :
    Measurable (fun y => Qsur N pFun g y a b) :=
  measurable_mul_of _ _ (meas_Wsur N pFun hpm g hg) (meas_Jsur N pFun hpm g hg) a b

lemma meas_sSur (g : Vec d) (hg : g ∈ N) (a : Fin d) :
    Measurable (fun x : Vec dObs × Vec (J + 1) => sSur N pFun g x a) := by
  refine measurable_mulVec_of (fun x : Vec dObs × Vec (J + 1) => Wsur N pFun g x.1)
    (fun x => sIn x.2 - sIn (pFun g x.1))
    (fun i j => (meas_Wsur N pFun hpm g hg i j).comp measurable_fst) (fun j => ?_) a
  exact ((measurable_pi_apply _).comp measurable_snd).sub
    ((meas_p N pFun hpm g hg _).comp measurable_fst)

lemma meas_DSsur (g : Vec d) (hg : g ∈ N) (a b : Fin d) :
    Measurable (fun x : Vec dObs × Vec (J + 1) => DSsur N pFun g x a b) :=
  measurable_dq N (fun g x => sSur N pFun g x a) (fun g' hg' => meas_sSur N pFun hpm g' hg' a) g hg b

lemma meas_DWsur (g : Vec d) (hg : g ∈ N) (a : Fin d) (j : Fin J) (b : Fin d) :
    Measurable (fun y => DWsur N pFun g y a j b) :=
  measurable_dq N (fun g y => Wsur N pFun g y a j) (fun g' hg' => meas_Wsur N pFun hpm g' hg' a j) g hg b

end Surr

/-! ### Agreement of surrogates with the true objects on good observations -/

section Agree
variable (N : Set (Vec d)) (hN : IsOpen N) (pFun : Vec d → Vec dObs → Vec (J + 1))

include hN

lemma Jsur_eq (y : Vec dObs) (hy : ∀ g ∈ N, DifferentiableAt ℝ (fun g => pFun g y) g)
    (g : Vec d) (hg : g ∈ N) : Jsur N pFun g y = Jf pFun g y := by
  funext j a
  have hd := hy g hg
  simp only [Jsur, Jf]
  rw [dq_eq N hN _ g hg a y ((differentiableAt_pi.1 hd) j.castSucc), jacobian_sIn _ g hd,
    fderiv_component _ g hd]

lemma Wsur_eq (y : Vec dObs) (hy : ∀ g ∈ N, DifferentiableAt ℝ (fun g => pFun g y) g)
    (g : Vec d) (hg : g ∈ N) : Wsur N pFun g y = Wf pFun g y := by
  simp only [Wsur, Wf, Jsur_eq N hN pFun y hy g hg]

lemma sSur_eq (x : Vec dObs × Vec (J + 1))
    (hy : ∀ g ∈ N, DifferentiableAt ℝ (fun g => pFun g x.1) g)
    (g : Vec d) (hg : g ∈ N) : sSur N pFun g x = sTil pFun g x := by
  simp only [sSur, sTil, Wsur_eq N hN pFun x.1 hy g hg]

lemma Qsur_eq (y : Vec dObs) (hy : ∀ g ∈ N, DifferentiableAt ℝ (fun g => pFun g y) g)
    (g : Vec d) (hg : g ∈ N) : Qsur N pFun g y = Wf pFun g y * Jf pFun g y := by
  simp only [Qsur, Wsur_eq N hN pFun y hy g hg, Jsur_eq N hN pFun y hy g hg]

lemma DSsur_eq (x : Vec dObs × Vec (J + 1))
    (hy : ∀ g ∈ N, DifferentiableAt ℝ (fun g => pFun g x.1) g)
    (hs : ∀ g ∈ N, DifferentiableAt ℝ (fun g => sTil pFun g x) g)
    (g : Vec d) (hg : g ∈ N) (a b : Fin d) :
    DSsur N pFun g x a b = fderiv ℝ (fun g => sTil pFun g x) g (Pi.single b 1) a := by
  have hev : (fun g => sSur N pFun g x a) =ᶠ[𝓝 g] (fun g => sTil pFun g x a) := by
    filter_upwards [hN.mem_nhds hg] with g' hg'
    rw [sSur_eq N hN pFun x hy g' hg']
  have hd : DifferentiableAt ℝ (fun g => sSur N pFun g x a) g :=
    (((differentiableAt_pi.1 (hs g hg)) a)).congr_of_eventuallyEq hev
  simp only [DSsur]
  rw [dq_eq N hN _ g hg b x hd, hev.fderiv_eq]
  -- component of the vector-valued derivative
  have hc : HasFDerivAt (fun g => sTil pFun g x a)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) a).comp
        (fderiv ℝ (fun g => sTil pFun g x) g)) g :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) a).hasFDerivAt.comp g
      (hs g hg).hasFDerivAt
  rw [hc.fderiv]
  rfl

lemma DWsur_eq (y : Vec dObs) (hy : ∀ g ∈ N, DifferentiableAt ℝ (fun g => pFun g y) g)
    (hW : ∀ g ∈ N, DifferentiableAt ℝ (fun g => Wf pFun g y) g)
    (g : Vec d) (hg : g ∈ N) (a : Fin d) (j : Fin J) (b : Fin d) :
    DWsur N pFun g y a j b = fderiv ℝ (fun g => Wf pFun g y a j) g (Pi.single b 1) := by
  have hev : (fun g => Wsur N pFun g y a j) =ᶠ[𝓝 g] (fun g => Wf pFun g y a j) := by
    filter_upwards [hN.mem_nhds hg] with g' hg'
    rw [Wsur_eq N hN pFun y hy g' hg']
  have hd0 : DifferentiableAt ℝ (fun g => Wf pFun g y a j) g :=
    (differentiableAt_pi.1 ((differentiableAt_pi.1 (hW g hg)) a)) j
  have hd : DifferentiableAt ℝ (fun g => Wsur N pFun g y a j) g := hd0.congr_of_eventuallyEq hev
  simp only [DWsur]
  rw [dq_eq N hN _ g hg b y hd, hev.fderiv_eq]

end Agree

end UnstructuredDemand.P7

-- ===== Solutions/P7/C2Good.lean =====


open Filter Topology Set

namespace UnstructuredDemand.P7

variable {d J dObs : ℕ}

lemma fderiv_pi_apply {ι : Type*} [Fintype ι] (F : Vec d → (ι → ℝ)) (g : Vec d)
    (hd : DifferentiableAt ℝ F g) (k : ι) (v : Vec d) :
    fderiv ℝ (fun g => F g k) g v = fderiv ℝ F g v k := by
  have h : HasFDerivAt (fun g => F g k)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k).comp (fderiv ℝ F g)) g :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k).hasFDerivAt.comp g hd.hasFDerivAt
  rw [h.fderiv]
  rfl

lemma abs_apply_le_opNorm {ι : Type*} [Fintype ι] (T : Vec d →L[ℝ] (ι → ℝ)) (b : Fin d) (k : ι) :
    |T (Pi.single b 1) k| ≤ ‖T‖ := by
  have h1 : |T (Pi.single b 1) k| ≤ ‖T (Pi.single b 1)‖ := by
    have := norm_le_pi_norm (T (Pi.single b 1)) k; rwa [Real.norm_eq_abs] at this
  refine h1.trans ((T.le_opNorm _).trans ?_)
  have : ‖(Pi.single b 1 : Vec d)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    by_cases h : i = b
    · subst h; simp
    · simp [Pi.single_apply, h]
  calc ‖T‖ * ‖(Pi.single b 1 : Vec d)‖ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = ‖T‖ := mul_one _

/-- Hypotheses describing one well-behaved observation `x = (y, c)`. -/
structure GoodObs (N : Set (Vec d)) (γ0 : Vec d) (pFun : Vec d → Vec dObs → Vec (J + 1))
    (x : Vec dObs × Vec (J + 1)) (DW Dσ : ℝ) : Prop where
  cp : ContDiffOn ℝ 2 (fun g => pFun g x.1) N
  cW : ∀ a j, ContDiffOn ℝ 1 (fun g => Wf pFun g x.1 a j) N
  sum1 : ∀ g ∈ N, ∑ k, pFun g x.1 k = 1
  pos0 : ∀ k, 0 < pFun γ0 x.1 k
  c01 : ∀ k, x.2 k = 0 ∨ x.2 k = 1
  csum : ∑ k, x.2 k = 1
  bp : ∀ g ∈ N, ‖pFun g x.1‖ ≤ Dσ
  bdp : ∀ g ∈ N, ‖fderiv ℝ (fun g => pFun g x.1) g‖ ≤ Dσ
  bW : ∀ g ∈ N, ∀ a j, |Wf pFun g x.1 a j| ≤ DW
  bdW : ∀ g ∈ N, ∀ a j b, |fderiv ℝ (fun g => Wf pFun g x.1 a j) g (Pi.single b 1)| ≤ DW

namespace GoodObs

variable {N : Set (Vec d)} {γ0 : Vec d} {pFun : Vec d → Vec dObs → Vec (J + 1)}
  {x : Vec dObs × Vec (J + 1)} {DW Dσ : ℝ}

lemma diffp (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) :
    ∀ g ∈ N, DifferentiableAt ℝ (fun g => pFun g x.1) g := fun g hg =>
  (h.cp.contDiffAt (hN.mem_nhds hg)).differentiableAt (by norm_num)

lemma diffW (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) (a : Fin d) (j : Fin J) :
    ∀ g ∈ N, DifferentiableAt ℝ (fun g => Wf pFun g x.1 a j) g := fun g hg =>
  ((h.cW a j).contDiffAt (hN.mem_nhds hg)).differentiableAt (by norm_num)

lemma diffWm (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) :
    ∀ g ∈ N, DifferentiableAt ℝ (fun g => Wf pFun g x.1) g := fun g hg =>
  differentiableAt_pi.2 fun a => differentiableAt_pi.2 fun j => h.diffW hN a j g hg

lemma pos (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) (B : Set (Vec d)) (hBo : IsOpen B)
    (hBc : Convex ℝ B) (hBN : B ⊆ N) (h0 : γ0 ∈ B) : ∀ g ∈ B, ∀ k, 0 < pFun g x.1 k :=
  pos_on_convex (fun g => pFun g x.1) B hBo hBc γ0 h0
    (fun g hg => h.diffp hN g (hBN hg)) (fun g hg => h.sum1 g (hBN hg)) h.pos0 DW
    (fun g hg a j => h.bW g (hBN hg) a j)

/-- On the positivity region the likelihood score equals the smooth score. -/
lemma score_eq (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) (g : Vec d) (hg : g ∈ N)
    (hpos : ∀ k, 0 < pFun g x.1 k) :
    (∑ k, (x.2 k / pFun g x.1 k) • gradient (fun g => pFun g x.1 k) g) = sTil pFun g x := by
  have hd := h.diffp hN g hg
  set σ := pFun g x.1
  have hV := isUnit_Vof σ hpos (h.sum1 g hg)
  have hWV := WV_of_unit (Jf pFun g x.1) σ hV
  refine score_identity (Jf pFun g x.1) (Wf pFun g x.1) σ hWV (fun k => (hpos k).ne') x.2 h.csum
    (fun k => gradient (fun g => pFun g x.1 k) g) ?_ ?_
  · intro j a
    rw [gradient_component _ g hd, Jf, jacobian_sIn _ g hd]
  · intro a
    have hsum0 := fderiv_sum_zero (fun g => pFun g x.1) N hN h.sum1 g hg hd (Pi.single a 1)
    rw [Fin.sum_univ_castSucc] at hsum0
    have hgl := grad_outside (Jf pFun g x.1) (Wf pFun g x.1) σ hWV (h.sum1 g hg) a
      (fderiv ℝ (fun g => pFun g x.1) g (Pi.single a 1) (Fin.last J))
      (by simpa only [Jf, jacobian_sIn _ g hd] using hsum0)
    rw [gradient_component _ g hd]
    exact hgl

/-- Derivative of the smooth score, entrywise. -/
lemma hasFDeriv_sTil (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) (g : Vec d) (hg : g ∈ N)
    (a : Fin d) :
    HasFDerivAt (fun g => sTil pFun g x a)
      (∑ j : Fin J, ((x.2 j.castSucc - pFun g x.1 j.castSucc) •
          fderiv ℝ (fun g => Wf pFun g x.1 a j) g -
        Wf pFun g x.1 a j • fderiv ℝ (fun g => pFun g x.1 j.castSucc) g)) g := by
  have hfun : (fun g => sTil pFun g x a) =
      fun g => ∑ j : Fin J, Wf pFun g x.1 a j * (x.2 j.castSucc - pFun g x.1 j.castSucc) := by
    funext g'
    simp only [sTil, Matrix.mulVec, dotProduct, Pi.sub_apply, sIn]
  rw [hfun]
  refine HasFDerivAt.fun_sum fun j _ => ?_
  have hW := (h.diffW hN a j g hg).hasFDerivAt
  have hp := ((differentiableAt_pi.1 (h.diffp hN g hg)) j.castSucc).hasFDerivAt
  have := hW.mul ((hasFDerivAt_const (x.2 j.castSucc) g).sub hp)
  refine this.congr_fderiv ?_
  ext v
  simp [smul_eq_mul]
  ring

lemma diff_sTil (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) :
    ∀ g ∈ N, DifferentiableAt ℝ (fun g => sTil pFun g x) g := fun g hg =>
  differentiableAt_pi.2 fun a => (h.hasFDeriv_sTil hN g hg a).differentiableAt

lemma fderiv_sTil_apply (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) (g : Vec d) (hg : g ∈ N)
    (a b : Fin d) :
    fderiv ℝ (fun g => sTil pFun g x) g (Pi.single b 1) a =
      ∑ j : Fin J, ((x.2 j.castSucc - pFun g x.1 j.castSucc) *
          fderiv ℝ (fun g => Wf pFun g x.1 a j) g (Pi.single b 1) -
        Wf pFun g x.1 a j * Jf pFun g x.1 j b) := by
  rw [← fderiv_pi_apply _ g (h.diff_sTil hN g hg) a, (h.hasFDeriv_sTil hN g hg a).fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Jf, jacobian_sIn _ g (h.diffp hN g hg), fderiv_pi_apply _ g (h.diffp hN g hg)]

lemma bound_DS (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) (g : Vec d) (hg : g ∈ N)
    (a b : Fin d) :
    |fderiv ℝ (fun g => sTil pFun g x) g (Pi.single b 1) a| ≤
      J * (DW * (1 + Dσ) + DW * Dσ) := by
  rw [h.fderiv_sTil_apply hN g hg a b]
  have hc : ∀ k, |x.2 k| ≤ 1 := fun k => by rcases h.c01 k with h0 | h0 <;> simp [h0]
  have hp : ∀ k, |pFun g x.1 k| ≤ Dσ := fun k => by
    have := norm_le_pi_norm (pFun g x.1) k
    rw [Real.norm_eq_abs] at this; exact this.trans (h.bp g hg)
  have hJ : ∀ j b, |Jf pFun g x.1 j b| ≤ Dσ := fun j b => by
    rw [Jf, jacobian_sIn _ g (h.diffp hN g hg)]
    exact (abs_apply_le_opNorm _ b _).trans (h.bdp g hg)
  calc |∑ j : Fin J, ((x.2 j.castSucc - pFun g x.1 j.castSucc) *
          fderiv ℝ (fun g => Wf pFun g x.1 a j) g (Pi.single b 1) -
        Wf pFun g x.1 a j * Jf pFun g x.1 j b)|
      ≤ ∑ j : Fin J, |((x.2 j.castSucc - pFun g x.1 j.castSucc) *
          fderiv ℝ (fun g => Wf pFun g x.1 a j) g (Pi.single b 1) -
        Wf pFun g x.1 a j * Jf pFun g x.1 j b)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin J, (DW * (1 + Dσ) + DW * Dσ) := Finset.sum_le_sum fun j _ => by
        have h1 := hc j.castSucc
        have h2 := hp j.castSucc
        have h3 := h.bdW g hg a j b
        have h4 := h.bW g hg a j
        have h5 := hJ j b
        have hDW : 0 ≤ DW := (abs_nonneg _).trans h4
        calc _ ≤ |x.2 j.castSucc - pFun g x.1 j.castSucc| *
              |fderiv ℝ (fun g => Wf pFun g x.1 a j) g (Pi.single b 1)| +
              |Wf pFun g x.1 a j| * |Jf pFun g x.1 j b| := by
              rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
          _ ≤ (1 + Dσ) * DW + DW * Dσ := by
              have : |x.2 j.castSucc - pFun g x.1 j.castSucc| ≤ 1 + Dσ :=
                (abs_sub _ _).trans (by linarith)
              have hA := abs_nonneg (fderiv ℝ (fun g => Wf pFun g x.1 a j) g (Pi.single b 1))
              have hB := abs_nonneg (Jf pFun g x.1 j b)
              have hC := abs_nonneg (Wf pFun g x.1 a j)
              have hDs : 0 ≤ Dσ := (abs_nonneg _).trans h2
              have e1 := mul_le_mul this h3 hA (by linarith)
              have e2 := mul_le_mul h4 h5 hB hDW
              linarith
          _ = DW * (1 + Dσ) + DW * Dσ := by ring
    _ = J * (DW * (1 + Dσ) + DW * Dσ) := by simp; ring

lemma contDiffOn_sTil (h : GoodObs N γ0 pFun x DW Dσ) :
    ContDiffOn ℝ 1 (fun g => sTil pFun g x) N := by
  refine contDiffOn_pi.2 fun a => ?_
  have hfun : (fun g => sTil pFun g x a) =
      fun g => ∑ j : Fin J, Wf pFun g x.1 a j * (x.2 j.castSucc - pFun g x.1 j.castSucc) := by
    funext g'
    simp only [sTil, Matrix.mulVec, dotProduct, Pi.sub_apply, sIn]
  rw [hfun]
  refine ContDiffOn.sum fun j _ => (h.cW a j).mul (contDiffOn_const.sub ?_)
  exact (contDiffOn_pi.1 (h.cp.of_le (by norm_num))) j.castSucc

lemma cont_DS (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) (a b : Fin d) :
    ContinuousOn (fun g => fderiv ℝ (fun g => sTil pFun g x) g (Pi.single b 1) a) N := by
  have hc := h.contDiffOn_sTil.continuousOn_fderiv_of_isOpen hN le_rfl
  have hev : Continuous (fun T : Vec d →L[ℝ] Vec d => T (Pi.single b 1) a) :=
    (continuous_apply a).comp (ContinuousLinearMap.apply ℝ (Vec d) (Pi.single b 1)).continuous
  exact hev.comp_continuousOn hc

lemma cont_J (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) (j : Fin J) (b : Fin d) :
    ContinuousOn (fun g => Jf pFun g x.1 j b) N := by
  have hc := h.cp.continuousOn_fderiv_of_isOpen hN (by norm_num)
  have hev : Continuous (fun T : Vec d →L[ℝ] Vec (J + 1) => T (Pi.single b 1) j.castSucc) :=
    (continuous_apply _).comp (ContinuousLinearMap.apply ℝ (Vec (J + 1)) (Pi.single b 1)).continuous
  refine (hev.comp_continuousOn hc).congr fun g hg => ?_
  simp only [Function.comp_apply, Jf]
  rw [jacobian_sIn _ g (h.diffp hN g hg)]

lemma cont_Q (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) (a b : Fin d) :
    ContinuousOn (fun g => (Wf pFun g x.1 * Jf pFun g x.1) a b) N := by
  simp only [Matrix.mul_apply]
  exact continuousOn_finset_sum _ fun j _ => (h.cW a j).continuousOn.mul (h.cont_J hN j b)

lemma bound_Q (h : GoodObs N γ0 pFun x DW Dσ) (hN : IsOpen N) (g : Vec d) (hg : g ∈ N)
    (a b : Fin d) : |(Wf pFun g x.1 * Jf pFun g x.1) a b| ≤ J * (DW * Dσ) := by
  simp only [Matrix.mul_apply]
  have hJ : ∀ j b, |Jf pFun g x.1 j b| ≤ Dσ := fun j b => by
    rw [Jf, jacobian_sIn _ g (h.diffp hN g hg)]
    exact (abs_apply_le_opNorm _ b _).trans (h.bdp g hg)
  calc |∑ j, Wf pFun g x.1 a j * Jf pFun g x.1 j b| ≤ ∑ j, |Wf pFun g x.1 a j * Jf pFun g x.1 j b| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin J, DW * Dσ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (h.bW g hg a j) (hJ j b) (abs_nonneg _) ((abs_nonneg _).trans (h.bW g hg a j))
    _ = J * (DW * Dσ) := by simp

end GoodObs

end UnstructuredDemand.P7

-- ===== Solutions/P7/C2A3.lean =====


open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace UnstructuredDemand.P7

variable {Ω : Type*} [MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}

section Rel
variable (E : Case2Experiment Ω dγ J dθ de dObs) (pFun : Vec dγ → Vec dObs → Vec (J + 1))
  (hrep : ∀ i g w, E.probability i g w = pFun g (E.obsState i w))
include hrep

lemma insideProbability_eq (i : ℕ) (g : Vec dγ) (w : Ω) :
    insideProbability E i g w = sIn (pFun g (E.obsState i w)) := by
  unfold insideProbability sIn; rw [hrep]

lemma insideJacobian_eq (i : ℕ) (g : Vec dγ) (w : Ω) :
    insideJacobian E i g w = Jf pFun g (E.obsState i w) := by
  unfold insideJacobian Jf
  congr 1
  funext x
  exact insideProbability_eq E pFun hrep i x w

lemma choiceCovariance_eq (i : ℕ) (g : Vec dγ) (w : Ω) :
    choiceCovariance E i g w = Vof (pFun g (E.obsState i w)) := by
  unfold choiceCovariance Vof; rw [insideProbability_eq E pFun hrep]

lemma wcj_eq (i : ℕ) (w : Ω) (g : Vec dγ) (q : Fin (dγ * J)) :
    weightedChoiceJacobian E i w g q =
      Wf pFun g (E.obsState i w) (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 := by
  unfold weightedChoiceJacobian Wf
  rw [insideJacobian_eq E pFun hrep, choiceCovariance_eq E pFun hrep]

lemma HHat_eq (n : ℕ) (w : Ω) :
    case2HHat E n w = matrixMean (fun i : Fin n =>
      Wf pFun (E.γHat n w) (E.obsState i w) * Jf pFun (E.γHat n w) (E.obsState i w)) := by
  unfold case2HHat Wf
  simp only [insideJacobian_eq E pFun hrep, choiceCovariance_eq E pFun hrep]

lemma H_eq (μ : Measure Ω) :
    case2H E μ = fun a b => ∫ w, (Wf pFun E.γ0 (E.obsState 0 w) *
      Jf pFun E.γ0 (E.obsState 0 w)) a b ∂μ := by
  unfold case2H Wf
  simp only [insideJacobian_eq E pFun hrep, choiceCovariance_eq E pFun hrep]
  rfl

lemma Lead_eq (n : ℕ) (w : Ω) :
    case2LeadingScore E n w = (Real.sqrt n) • vecMean (fun i : Fin n =>
      sTil pFun E.γ0 (E.obsState i w, E.choice i w)) := by
  unfold case2LeadingScore sTil Wf
  simp only [insideJacobian_eq E pFun hrep, choiceCovariance_eq E pFun hrep,
    insideProbability_eq E pFun hrep]
  rfl

lemma Score_eq (n : ℕ) (w : Ω) :
    case2Score E n w = vecMean (fun i : Fin n =>
      ∑ k, (E.choice i w k / pFun (E.γHat n w) (E.obsState i w) k) •
        gradient (fun g => pFun g (E.obsState i w) k) (E.γHat n w)) := by
  unfold case2Score
  simp only [hrep]

end Rel

/-- A dense-set argument: a continuous function equal to `c` on a dense subset of an
open set equals `c` on it. -/
lemma eqOn_of_dense {f : Vec dγ → ℝ} {N Q : Set (Vec dγ)} (hN : IsOpen N) (hQ : Dense Q)
    (hf : ContinuousOn f N) (c : ℝ) (hc : ∀ q ∈ Q ∩ N, f q = c) : ∀ g ∈ N, f g = c := by
  intro g hg
  have hcl : g ∈ closure (N ∩ Q) := hQ.open_subset_closure_inter hN hg
  haveI : (𝓝[N ∩ Q] g).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have ht : Tendsto f (𝓝[N ∩ Q] g) (𝓝 (f g)) :=
    ((hf g hg).mono inter_subset_left)
  have ht2 : Tendsto f (𝓝[N ∩ Q] g) (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (hc q ⟨hq.2, hq.1⟩).symm
  exact tendsto_nhds_unique ht ht2

/-- `|D|` is in `L^p` when `|D|^p` is integrable. -/
lemma memLp_abs_of_rpow {μ : Measure Ω} (D : Ω → ℝ) {p : ℝ} (hp : 0 < p)
    (h : Integrable (fun w => Real.rpow |D w| p) μ) :
    MemLp (fun w => |D w|) (ENNReal.ofReal p) μ := by
  have hm : AEStronglyMeasurable (fun w => |D w|) μ := by
    have h1 := h.aestronglyMeasurable
    have hc : Continuous (fun t : ℝ => Real.rpow t p⁻¹) := by
      exact Real.continuous_rpow_const (inv_nonneg.2 hp.le)
    have := hc.comp_aestronglyMeasurable h1
    refine this.congr (Eventually.of_forall fun w => ?_)
    simp only [Function.comp_apply]
    exact Real.rpow_rpow_inv (abs_nonneg _) hp.ne'
  rw [← integrable_norm_rpow_iff hm (by simpa using hp) ENNReal.ofReal_ne_top]
  refine h.congr (Eventually.of_forall fun w => ?_)
  simp [ENNReal.toReal_ofReal hp.le, abs_abs]

/-- Everything we use from Assumption 3, in unpacked form. -/
structure A3Pack (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) where
  pFun : Vec dγ → Vec dObs → Vec (J + 1)
  N : Set (Vec dγ)
  DW : ℕ → Ω → ℝ
  Dσ : ℕ → Ω → ℝ
  hrep : ∀ i g w, E.probability i g w = pFun g (E.obsState i w)
  hpm : ∀ g ∈ N, Measurable (pFun g)
  hNo : IsOpen N
  hγ0 : E.γ0 ∈ N
  good : ∀ i, ∀ᵐ w ∂μ, GoodObs N E.γ0 pFun (E.obsState i w, E.choice i w) (DW i w) (Dσ i w)
  hDW : MemLp (DW 0) 2 μ
  hDσ : MemLp (Dσ 0) 2 μ
  hξm : ∀ i, Measurable (fun w => (E.obsState i w, E.choice i w))
  hind : iIndepFun (fun i w => (E.obsState i w, E.choice i w)) μ
  hid : ∀ i, IdentDistrib (fun w => (E.obsState i w, E.choice i w))
    (fun w => (E.obsState 0 w, E.choice 0 w)) μ μ
  hcm : ∀ (i : ℕ) (A : Set Ω),
    MeasurableSet[MeasurableSpace.comap (E.obsState i) inferInstance] A →
      ∀ j : Fin (J + 1),
        (∫ w in A, E.choice i w j ∂μ) = ∫ w in A, E.probability i E.γ0 w j ∂μ
  hobs : ∀ i, Measurable (E.obsState i)
  hch : ∀ i, Measurable (E.choice i)
  hH : IsPositiveDefinite (case2H E μ)

theorem a3pack (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hA3 : Case2Assumption3 E μ) : Nonempty (A3Pack E μ) := by
  obtain ⟨_, _, _, _, _, hmeas, hind, hid, ⟨_, pFun, hfm, hrep⟩, hchoice, hpsum,
    hcm, ⟨N, hNo, hγN, hNΓ, hpos, _, ⟨Dσ, hDσ⟩, ⟨p, hp, ⟨DW, hDW⟩⟩⟩, hH⟩ := hA3
  have hrep' : ∀ i g w, E.probability i g w = pFun g (E.obsState i w) :=
    fun i g w => (hrep i g w).2
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense (Vec dγ)
  haveI : Countable ↥(Q ∩ N) := (hQc.mono inter_subset_left).to_subtype
  refine ⟨⟨pFun, N, fun i w => abs (DW i w), fun i w => abs (Dσ i w), hrep',
    fun g hg => (hfm g (hNΓ hg)).2, hNo, hγN, ?_, ?_, ?_,
    fun i => (hmeas i).1.prodMk (hmeas i).2, hind, fun i => (hid i).symm, hcm,
    fun i => (hmeas i).1, fun i => (hmeas i).2, hH⟩⟩
  · intro i
    have h5 : ∀ᵐ w ∂μ, ∀ q : ↥(Q ∩ N), ∑ k, E.probability i q w k = 1 :=
      ae_all_iff.2 fun q => hpsum i q (hNΓ q.2.2)
    filter_upwards [(hDσ i).2, (hDW i).2, hchoice i, hpos i E.γ0 hγN, h5] with w h1 h2 h3 h4 h5
    set y := E.obsState i w
    have hf : (fun g => E.probability i g w) = fun g => pFun g y := funext fun g => hrep' i g w
    have hcp : ContDiffOn ℝ 2 (fun g => pFun g y) N := by rw [← hf]; exact h1.2.1
    have hWfun : ∀ a j, (fun g => Wf pFun g y a j) =
        fun g => weightedChoiceJacobian E i w g (finProdFinEquiv (a, j)) := by
      intro a j; funext g
      rw [wcj_eq E pFun hrep', Equiv.symm_apply_apply]
    have hWd : ∀ g ∈ N, DifferentiableAt ℝ (weightedChoiceJacobian E i w) g := fun g hg =>
      (h2.2.1.contDiffAt (hNo.mem_nhds hg)).differentiableAt (by norm_num)
    refine ⟨hcp, fun a j => ?_, ?_, ?_, fun k => (h3.1 k), h3.2, ?_, ?_, ?_, ?_⟩
    · rw [hWfun a j]
      exact contDiffOn_pi.1 h2.2.1 _
    · refine eqOn_of_dense hNo hQd ?_ 1 fun q hq => ?_
      · exact continuousOn_finset_sum _ fun k _ =>
          (contDiffOn_pi.1 hcp k).continuousOn
      · have := h5 ⟨q, hq⟩
        simpa [hrep'] using this
    · intro k; have := h4 k; rwa [hrep'] at this
    · intro g hg
      have := (h1.2.2 g hg).1
      simp only [hrep'] at this
      exact this.trans (le_abs_self _)
    · intro g hg
      have := (h1.2.2 g hg).2.1
      simp only [hrep'] at this
      exact this.trans (le_abs_self _)
    · intro g hg a j
      have := (h2.2.2 g hg).1
      have h0 := norm_le_pi_norm (weightedChoiceJacobian E i w g) (finProdFinEquiv (a, j))
      rw [Real.norm_eq_abs] at h0
      have e : weightedChoiceJacobian E i w g (finProdFinEquiv (a, j)) = Wf pFun g y a j := by
        rw [wcj_eq E pFun hrep', Equiv.symm_apply_apply]
      rw [e] at h0
      exact h0.trans (this.trans (le_abs_self _))
    · intro g hg a j b
      rw [hWfun a j, fderiv_pi_apply _ g (hWd g hg)]
      exact (abs_apply_le_opNorm _ b _).trans (((h2.2.2 g hg).2).trans (le_abs_self _))
  · have h := memLp_abs_of_rpow (DW 0) (by linarith) (hDW 0).1
    refine h.mono_exponent ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal hp.le
  · have h := memLp_abs_of_rpow (Dσ 0) (by norm_num) (hDσ 0).1
    simpa using h

end UnstructuredDemand.P7

-- ===== Solutions/P7/WP1.lean =====


open Filter MeasureTheory Topology
open scoped ENNReal

namespace UnstructuredDemand.P7

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma wp1_mono {P Q : ℕ → Ω → Prop} (hPQ : ∀ n w, P n w → Q n w)
    (hP : WithProbabilityOne μ P) : WithProbabilityOne μ Q := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hP (fun n => zero_le)
    (fun n => measure_mono fun w hw => fun h => hw (hPQ n w h))

lemma wp1_and {P Q : ℕ → Ω → Prop} (hP : WithProbabilityOne μ P) (hQ : WithProbabilityOne μ Q) :
    WithProbabilityOne μ (fun n w => P n w ∧ Q n w) := by
  have h := hP.add hQ
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => zero_le)
    (fun n => ?_)
  refine (measure_mono fun w hw => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_setOf_eq, not_and_or] at hw
  exact hw

lemma wp1_ae {R : Ω → Prop} (hR : ∀ᵐ w ∂μ, R w) : WithProbabilityOne μ (fun _ w => R w) := by
  have h0 : μ {w | ¬ R w} = 0 := ae_iff.1 hR
  unfold WithProbabilityOne
  simp only [h0]
  exact tendsto_const_nhds

lemma wp1_eventually {P Q : ℕ → Ω → Prop} (hPQ : ∀ᶠ n in atTop, ∀ w, P n w → Q n w)
    (hP : WithProbabilityOne μ P) : WithProbabilityOne μ Q := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hP
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [hPQ] with n hn
  exact measure_mono fun w hw => fun h => hw (hn w h)

lemma wp1_true : WithProbabilityOne μ (fun (_ : ℕ) (_ : Ω) => True) := by
  unfold WithProbabilityOne; simp

/-- Convergence in probability gives closeness with probability tending to one. -/
lemma wp1_of_tim {E : Type*} [NormedAddCommGroup E] (f : ℕ → Ω → E) (g : Ω → E)
    (h : TendstoInMeasure μ f atTop g) (ε : ℝ) (hε : 0 < ε) :
    WithProbabilityOne μ (fun n w => ‖f n w - g w‖ < ε) := by
  have := tendstoInMeasure_iff_dist.1 h (ε / 2) (by positivity)
  have h2 : ∀ n, μ {w | ¬ ‖f n w - g w‖ < ε} ≤ μ {w | ε / 2 ≤ dist (f n w) (g w)} := by
    intro n
    refine measure_mono fun w hw => ?_
    simp only [Set.mem_setOf_eq, not_lt] at hw ⊢
    rw [dist_eq_norm]; linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun n => zero_le) h2

lemma tim_of_wp1 {E : Type*} [NormedAddCommGroup E] (f : ℕ → Ω → E) (g : Ω → E)
    (h : ∀ ε > 0, WithProbabilityOne μ (fun n w => ‖f n w - g w‖ < ε)) :
    TendstoInMeasure μ f atTop g := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have := h ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun n => zero_le)
    (fun n => measure_mono fun w hw => ?_)
  simp only [Set.mem_setOf_eq, not_lt] at hw ⊢
  rwa [dist_eq_norm] at hw

lemma stochLittleO_one_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : ℕ → Ω → E) :
    StochLittleO μ X (fun _ => 1) ↔ ∀ ε > 0, WithProbabilityOne μ (fun n w => ‖X n w‖ < ε) := by
  unfold StochLittleO
  simp only [inv_one, one_smul]
  constructor
  · intro h ε hε
    simpa using wp1_of_tim X (fun _ => 0) h ε hε
  · intro h
    exact tim_of_wp1 X (fun _ => 0) (fun ε hε => by simpa using h ε hε)

lemma wp1_forall {ι : Type*} [Fintype ι] (P : ι → ℕ → Ω → Prop)
    (h : ∀ a, WithProbabilityOne μ (P a)) : WithProbabilityOne μ (fun n w => ∀ a, P a n w) := by
  have hs : Tendsto (fun n => ∑ a, μ {w | ¬ P a n w}) atTop (𝓝 (∑ _a : ι, (0 : ℝ≥0∞))) :=
    tendsto_finset_sum _ fun a _ => h a
  rw [Finset.sum_const_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun n => zero_le)
    (fun n => ?_)
  have : {w | ¬ ∀ a, P a n w} = ⋃ a, {w | ¬ P a n w} := by
    ext w; simp
  rw [this]
  exact measure_iUnion_fintype_le μ _

end UnstructuredDemand.P7

-- ===== Solutions/P7/CH.lean =====


open Filter Topology Set MeasureTheory ProbabilityTheory Finset

namespace UnstructuredDemand.P7

variable {Ω : Type*} [MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}

lemma integrable_prod_of_memLp {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun w => f w * g w) μ := by
  refine Integrable.mono' ((hf.integrable_sq.add hg.integrable_sq).div_const 2)
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have := two_mul_le_add_sq |f w| |g w|
  simp only [sq_abs] at this
  simp only [Pi.add_apply]
  linarith

lemma matrixMean_apply {m n k : ℕ} (A : Fin k → Mat m n) (a : Fin m) (b : Fin n) :
    matrixMean A a b = (k : ℝ)⁻¹ * ∑ i, A i a b := by
  simp [matrixMean, Matrix.smul_apply, Matrix.sum_apply]

lemma vecMean_apply {d n : ℕ} (x : Fin n → Vec d) (a : Fin d) :
    vecMean x a = (n : ℝ)⁻¹ * ∑ i, x i a := by
  simp [vecMean, Finset.sum_apply]

variable (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Entrywise consistency of the sample information matrix at a consistent `γ̂`. -/
theorem HHat_consistent_pack (P : A3Pack E μ)
    (hγ : ∀ ε > 0, WithProbabilityOne μ (fun n w => ‖E.γHat n w - E.γ0‖ < ε))
    (a b : Fin dγ) (ε : ℝ) (hε : 0 < ε) :
    WithProbabilityOne μ (fun n w => |case2HHat E n w a b - case2H E μ a b| < ε) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 P.hNo E.γ0 P.hγ0
  set ξ : ℕ → Ω → Vec dObs × Vec (J + 1) := fun i w => (E.obsState i w, E.choice i w)
  set Φ : Vec dγ → Vec dObs × Vec (J + 1) → ℝ := fun g x => Qsur P.N P.pFun g x.1 a b
  have hΦm : ∀ g ∈ P.N, Measurable (Φ g) := fun g hg =>
    (meas_Qsur P.N P.pFun P.hpm g hg a b).comp measurable_fst
  have hD : Integrable (fun w => (J : ℝ) * (P.DW 0 w * P.Dσ 0 w)) μ :=
    (integrable_prod_of_memLp P.hDW P.hDσ).const_mul _
  have hcont : ∀ i, ∀ᵐ w ∂μ, ContinuousOn (fun g => Φ g (ξ i w)) P.N := by
    intro i
    filter_upwards [P.good i] with w hw
    refine (hw.cont_Q P.hNo a b).congr fun g hg => ?_
    simp only [Φ, ξ]
    rw [Qsur_eq P.N P.hNo P.pFun _ (hw.diffp P.hNo) g hg]
  have hbound : ∀ᵐ w ∂μ, ∀ g ∈ P.N, |Φ g (ξ 0 w)| ≤ J * (P.DW 0 w * P.Dσ 0 w) := by
    filter_upwards [P.good 0] with w hw g hg
    simp only [Φ, ξ]
    rw [Qsur_eq P.N P.hNo P.pFun _ (hw.diffp P.hNo) g hg]
    exact hw.bound_Q P.hNo g hg a b
  obtain ⟨δ, hδ, hU⟩ := local_ulln μ ξ P.hξm P.hind P.hid P.N P.hNo E.γ0 P.hγ0 Φ hΦm _ hD hcont
    hbound (ε / 2) (by positivity)
  have hHab : case2H E μ a b = ∫ w, Φ E.γ0 (ξ 0 w) ∂μ := by
    rw [H_eq E P.pFun P.hrep]
    refine integral_congr_ae ?_
    filter_upwards [P.good 0] with w hw
    simp only [Φ, ξ]
    rw [Qsur_eq P.N P.hNo P.pFun _ (hw.diffp P.hNo) E.γ0 P.hγ0]
  have hall := wp1_and (wp1_and hU (hγ (min δ r) (lt_min hδ hr))) (wp1_ae (ae_all_iff.2 P.good))
  refine wp1_mono (fun n w ⟨⟨hU', hγ'⟩, hgood⟩ => ?_) hall
  have hγN : E.γHat n w ∈ P.N := hball (by
    rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hγ' (min_le_right _ _))
  have hH : case2HHat E n w a b = (n : ℝ)⁻¹ * ∑ i ∈ range n, Φ (E.γHat n w) (ξ i w) := by
    rw [HHat_eq E P.pFun P.hrep, matrixMean_apply]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun i => Φ (E.γHat n w) (ξ i w))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Φ, ξ]
    rw [Qsur_eq P.N P.hNo P.pFun _ ((hgood i).diffp P.hNo) _ hγN]
  rw [hH, hHab]
  have := hU' (E.γHat n w) (lt_of_lt_of_le hγ' (min_le_left _ _))
  linarith

/-- Consistency of the sample information matrix `Ĥ` (platform form). -/
theorem HHat_consistent (hA3 : Case2Assumption3 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0) (fun _ ↦ 1)) :
    StochLittleOMatrix μ (fun n w ↦ case2HHat E n w - case2H E μ) (fun _ ↦ 1) := by
  obtain ⟨P⟩ := a3pack E μ hA3
  have hγ' := (stochLittleO_one_iff (μ := μ) _).1 hγ
  intro a b
  refine (stochLittleO_one_iff (μ := μ) _).2 fun ε hε => ?_
  refine wp1_mono (fun n w h => ?_) (HHat_consistent_pack E μ P hγ' a b ε hε)
  simpa [Matrix.sub_apply, Real.norm_eq_abs] using h

end UnstructuredDemand.P7


-- ===== Solutions/P7/CL.lean =====


open Filter Topology Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace UnstructuredDemand.P7

variable {Ω : Type*} [MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}

lemma GoodObs.p0_bounds {d J dObs : ℕ} {N : Set (Vec d)} {γ0 : Vec d}
    {pFun : Vec d → Vec dObs → Vec (J + 1)} {x : Vec dObs × Vec (J + 1)} {DW Dσ : ℝ}
    (h : GoodObs N γ0 pFun x DW Dσ) (hγ0 : γ0 ∈ N) (k : Fin (J + 1)) :
    0 < pFun γ0 x.1 k ∧ pFun γ0 x.1 k ≤ 1 :=
  ⟨h.pos0 k, by
    rw [← h.sum1 γ0 hγ0]
    exact Finset.single_le_sum (fun l _ => (h.pos0 l).le) (Finset.mem_univ k)⟩

lemma GoodObs.abs_resid_le {d J dObs : ℕ} {N : Set (Vec d)} {γ0 : Vec d}
    {pFun : Vec d → Vec dObs → Vec (J + 1)} {x : Vec dObs × Vec (J + 1)} {DW Dσ : ℝ}
    (h : GoodObs N γ0 pFun x DW Dσ) (hγ0 : γ0 ∈ N) (k : Fin (J + 1)) :
    |x.2 k - pFun γ0 x.1 k| ≤ 1 := by
  obtain ⟨h1, h2⟩ := h.p0_bounds hγ0 k
  rw [abs_le]
  rcases h.c01 k with hc | hc <;> rw [hc] <;> constructor <;> linarith

variable (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) [IsProbabilityMeasure μ]

lemma cond_mean_gen {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (F s c : Ω → ℝ)
    (hFm : StronglyMeasurable[m] F) (hsm : StronglyMeasurable[m] s) (hcm : Measurable c)
    (hFi : Integrable F μ) (hcb : ∀ᵐ w ∂μ, ‖c w‖ ≤ 1) (hsb : ∀ᵐ w ∂μ, ‖s w‖ ≤ 1)
    (hset : ∀ A, MeasurableSet[m] A → ∫ w in A, c w ∂μ = ∫ w in A, s w ∂μ) :
    ∫ w, F w * c w ∂μ = ∫ w, F w * s w ∂μ := by
  have hci : Integrable c μ := Integrable.of_bound hcm.aestronglyMeasurable 1 hcb
  have hsi : Integrable s μ := Integrable.of_bound (hsm.mono hm).aestronglyMeasurable 1 hsb
  have hFc : Integrable (F * c) μ := by
    refine hFi.norm.mono' (hFi.aestronglyMeasurable.mul hci.aestronglyMeasurable) ?_
    filter_upwards [hcb] with w hw
    rw [Pi.mul_apply, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hw
  have heq : s =ᵐ[μ] μ[c | m] :=
    ae_eq_condExp_of_forall_setIntegral_eq hm hci (fun A _ _ => hsi.integrableOn)
      (fun A hA _ => (hset A hA).symm) hsm.aestronglyMeasurable
  calc ∫ w, F w * c w ∂μ = ∫ w, (μ[F * c | m]) w ∂μ := (integral_condExp hm).symm
    _ = ∫ w, (F * μ[c | m]) w ∂μ :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hFm hFc hci)
    _ = ∫ w, F w * s w ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [heq] with w hw
        simp [hw]

/-- Conditional mean restriction of Assumption 3(iv), integrated against a function of
the observed state. -/
lemma cond_mean (P : A3Pack E μ) (i : ℕ) (F : Vec dObs → ℝ) (hF : Measurable F)
    (hFi : Integrable (fun w => F (E.obsState i w)) μ) (j : Fin (J + 1)) :
    ∫ w, F (E.obsState i w) * E.choice i w j ∂μ =
      ∫ w, F (E.obsState i w) * P.pFun E.γ0 (E.obsState i w) j ∂μ := by
  refine cond_mean_gen (m := MeasurableSpace.comap (E.obsState i) inferInstance) μ
    (P.hobs i).comap_le _ _ _ (hF.comp (comap_measurable (E.obsState i))).stronglyMeasurable
    (((measurable_pi_apply j).comp (P.hpm _ P.hγ0)).comp
      (comap_measurable (E.obsState i))).stronglyMeasurable
    ((measurable_pi_apply j).comp (P.hch i)) hFi ?_ ?_ ?_
  · filter_upwards [P.good i] with w hw
    have h := hw.c01 j
    simp only at h
    rcases h with h | h <;> simp [h]
  · filter_upwards [P.good i] with w hw
    obtain ⟨h1, h2⟩ := hw.p0_bounds P.hγ0 j
    simp only at h1 h2
    rw [Real.norm_eq_abs, abs_of_pos h1]; exact h2
  · intro A hA
    have := P.hcm i A hA j
    simp only [P.hrep] at this
    exact this

lemma obs_identDistrib (P : A3Pack E μ) (i : ℕ) :
    IdentDistrib (E.obsState i) (E.obsState 0) μ μ :=
  (P.hid i).comp measurable_fst

lemma W_integrable (P : A3Pack E μ) (i : ℕ) (a : Fin dγ) (j : Fin J) :
    Integrable (fun w => Wsur P.N P.pFun E.γ0 (E.obsState i w) a j) μ := by
  have hm := meas_Wsur P.N P.pFun P.hpm E.γ0 P.hγ0 a j
  have h0 : Integrable (fun w => Wsur P.N P.pFun E.γ0 (E.obsState 0 w) a j) μ := by
    refine (P.hDW.integrable one_le_two).mono' (hm.comp (P.hobs 0)).aestronglyMeasurable ?_
    filter_upwards [P.good 0] with w hw
    rw [Real.norm_eq_abs, Wsur_eq P.N P.hNo P.pFun _ (hw.diffp P.hNo) E.γ0 P.hγ0]
    exact hw.bW E.γ0 P.hγ0 a j
  exact ((obs_identDistrib E μ P i).comp hm).integrable_iff.2 h0

lemma sSur_expand (P : A3Pack E μ) (x : Vec dObs × Vec (J + 1)) (a : Fin dγ) :
    sSur P.N P.pFun E.γ0 x a = ∑ j : Fin J, (Wsur P.N P.pFun E.γ0 x.1 a j * x.2 j.castSucc -
      Wsur P.N P.pFun E.γ0 x.1 a j * P.pFun E.γ0 x.1 j.castSucc) := by
  simp only [sSur, Matrix.mulVec, dotProduct, sIn, Pi.sub_apply, mul_sub]

lemma Y_mean_zero (P : A3Pack E μ) (i : ℕ) (a : Fin dγ) :
    ∫ w, sSur P.N P.pFun E.γ0 (E.obsState i w, E.choice i w) a ∂μ = 0 := by
  have hWm := fun j => meas_Wsur P.N P.pFun P.hpm E.γ0 P.hγ0 a j
  have hint1 : ∀ j : Fin J, Integrable (fun w => Wsur P.N P.pFun E.γ0 (E.obsState i w) a j *
      E.choice i w j.castSucc) μ := by
    intro j
    refine (W_integrable E μ P i a j).norm.mono'
      ((W_integrable E μ P i a j).aestronglyMeasurable.mul
        ((measurable_pi_apply _).comp (P.hch i)).aestronglyMeasurable) ?_
    filter_upwards [P.good i] with w hw
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    have h := hw.c01 j.castSucc
    simp only at h
    rcases h with h | h <;> simp [h]
  have hint2 : ∀ j : Fin J, Integrable (fun w => Wsur P.N P.pFun E.γ0 (E.obsState i w) a j *
      P.pFun E.γ0 (E.obsState i w) j.castSucc) μ := by
    intro j
    refine (W_integrable E μ P i a j).norm.mono'
      ((W_integrable E μ P i a j).aestronglyMeasurable.mul
        (((measurable_pi_apply _).comp (P.hpm _ P.hγ0)).comp (P.hobs i)).aestronglyMeasurable) ?_
    filter_upwards [P.good i] with w hw
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    obtain ⟨h1, h2⟩ := hw.p0_bounds P.hγ0 j.castSucc
    simp only at h1 h2
    rw [Real.norm_eq_abs, abs_of_pos h1]; exact h2
  have hexp : (fun w => sSur P.N P.pFun E.γ0 (E.obsState i w, E.choice i w) a) =
      fun w => ∑ j : Fin J, (Wsur P.N P.pFun E.γ0 (E.obsState i w) a j * E.choice i w j.castSucc -
        Wsur P.N P.pFun E.γ0 (E.obsState i w) a j * P.pFun E.γ0 (E.obsState i w) j.castSucc) := by
    funext w; rw [sSur_expand E μ P]
  have hsum := integral_finsetSum (μ := μ) (Finset.univ : Finset (Fin J))
    (f := fun j w => Wsur P.N P.pFun E.γ0 (E.obsState i w) a j * E.choice i w j.castSucc -
        Wsur P.N P.pFun E.γ0 (E.obsState i w) a j * P.pFun E.γ0 (E.obsState i w) j.castSucc)
    (fun j _ => (hint1 j).sub (hint2 j))
  rw [hexp, hsum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_sub (hint1 j) (hint2 j),
    cond_mean E μ P i _ (hWm j) (W_integrable E μ P i a j) j.castSucc, sub_self]

lemma Y_memLp (P : A3Pack E μ) (i : ℕ) (a : Fin dγ) :
    MemLp (fun w => sSur P.N P.pFun E.γ0 (E.obsState i w, E.choice i w) a) 2 μ := by
  have hm := meas_sSur P.N P.pFun P.hpm E.γ0 P.hγ0 a
  have h0 : MemLp (fun w => sSur P.N P.pFun E.γ0 (E.obsState 0 w, E.choice 0 w) a) 2 μ := by
    refine (P.hDW.const_mul (J : ℝ)).of_le (hm.comp (P.hξm 0)).aestronglyMeasurable ?_
    filter_upwards [P.good 0] with w hw
    rw [sSur_expand E μ P, Real.norm_eq_abs, Real.norm_eq_abs]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans ?_ (le_abs_self _))
    calc ∑ j : Fin J, |Wsur P.N P.pFun E.γ0 (E.obsState 0 w) a j * E.choice 0 w j.castSucc -
          Wsur P.N P.pFun E.γ0 (E.obsState 0 w) a j * P.pFun E.γ0 (E.obsState 0 w) j.castSucc|
        ≤ ∑ _j : Fin J, P.DW 0 w := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← mul_sub, abs_mul, Wsur_eq P.N P.hNo P.pFun _ (hw.diffp P.hNo) E.γ0 P.hγ0]
          have h1 := hw.bW E.γ0 P.hγ0 a j
          have h2 := hw.abs_resid_le P.hγ0 j.castSucc
          calc |Wf P.pFun E.γ0 (E.obsState 0 w) a j| *
                |E.choice 0 w j.castSucc - P.pFun E.γ0 (E.obsState 0 w) j.castSucc|
              ≤ |Wf P.pFun E.γ0 (E.obsState 0 w) a j| * 1 :=
                mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
            _ ≤ P.DW 0 w := by rw [mul_one]; exact h1
      _ = (J : ℝ) * P.DW 0 w := by simp
  exact ((P.hid i).comp hm).memLp_iff.2 h0

/-- The leading score is bounded in probability: it is eventually below any sequence
tending to infinity, with probability tending to one. -/
theorem Lead_bounded (P : A3Pack E μ) (C : ℕ → ℝ) (hC : Tendsto C atTop atTop) :
    WithProbabilityOne μ (fun n w => ‖case2LeadingScore E n w‖ ≤ C n) := by
  have hcoord : ∀ a : Fin dγ,
      WithProbabilityOne μ (fun n w => |case2LeadingScore E n w a| ≤ C n) := by
    intro a
    set Y : ℕ → Ω → ℝ := fun i w => sSur P.N P.pFun E.γ0 (E.obsState i w, E.choice i w) a
      with hYdef
    have hm := meas_sSur P.N P.pFun P.hpm E.γ0 P.hγ0 a
    have hY2 : ∀ i, MemLp (Y i) 2 μ := fun i => Y_memLp E μ P i a
    have hY0 : ∀ i, ∫ w, Y i w ∂μ = 0 := fun i => Y_mean_zero E μ P i a
    have hindY : ∀ i k, i ≠ k → IndepFun (Y i) (Y k) μ := fun i k hik =>
      (P.hind.comp (fun _ x => sSur P.N P.pFun E.γ0 x a) (fun _ => hm)).indepFun hik
    set v : ℝ := Var[Y 0; μ] with hv
    set S : ℕ → Ω → ℝ := fun n w => ∑ i ∈ range n, Y i w with hS
    have hS2 : ∀ n, MemLp (S n) 2 μ := fun n => by
      have := memLp_finsetSum' (range n) (fun i _ => hY2 i)
      convert this using 1
      ext w; simp [hS]
    have hSmean : ∀ n, ∫ w, S n w ∂μ = 0 := fun n => by
      simp only [hS]
      rw [integral_finsetSum _ (fun i _ => (hY2 i).integrable one_le_two)]
      simp [hY0]
    have hSvar : ∀ n, Var[S n; μ] = n * v := fun n => by
      have h1 : Var[∑ i ∈ range n, Y i; μ] = ∑ i ∈ range n, Var[Y i; μ] :=
        IndepFun.variance_sum (fun i _ => hY2 i) (fun i _ k _ hik => hindY i k hik)
      have h2 : S n = ∑ i ∈ range n, Y i := by ext w; simp [hS]
      rw [h2, h1]
      have h3 : ∀ i ∈ range n, Var[Y i; μ] = v := fun i _ =>
        ((P.hid i).comp hm).variance_eq
      rw [Finset.sum_congr rfl h3]
      simp
    -- the leading score coordinate on the good event
    have hLead : ∀ᵐ w ∂μ, ∀ n, case2LeadingScore E n w a =
        Real.sqrt n * ((n : ℝ)⁻¹ * S n w) := by
      filter_upwards [ae_all_iff.2 P.good] with w hw n
      rw [Lead_eq E P.pFun P.hrep, Pi.smul_apply, smul_eq_mul, vecMean_apply]
      congr 2
      show _ = ∑ i ∈ range n, Y i w
      rw [← Fin.sum_univ_eq_sum_range (fun i => Y i w)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hYdef]
      rw [sSur_eq P.N P.hNo P.pFun _ ((hw i).diffp P.hNo) E.γ0 P.hγ0]
    have hbound : ∀ᶠ n in atTop, μ {w | ¬ |case2LeadingScore E n w a| ≤ C n} ≤
        ENNReal.ofReal (v / C n ^ 2) := by
      filter_upwards [hC.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hCn hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
      have hcheb := meas_ge_le_variance_div_sq (hS2 n) (c := C n * Real.sqrt n) (by positivity)
      rw [hSvar n, hSmean n] at hcheb
      have hval : (n : ℝ) * v / (C n * Real.sqrt n) ^ 2 = v / C n ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hn'.le]; field_simp
      rw [hval] at hcheb
      refine le_trans (measure_mono_ae ?_) hcheb
      filter_upwards [hLead] with w hw hbad'
      have hbad : C n < |Real.sqrt n * ((n : ℝ)⁻¹ * S n w)| := by
        have : ¬ |case2LeadingScore E n w a| ≤ C n := hbad'
        rw [hw n, not_le] at this
        exact this
      show C n * Real.sqrt n ≤ |S n w - 0|
      rw [sub_zero]
      have he : Real.sqrt n * ((n : ℝ)⁻¹ * S n w) = S n w / Real.sqrt n := by
        rw [eq_div_iff hsq.ne']
        calc Real.sqrt n * ((n : ℝ)⁻¹ * S n w) * Real.sqrt n
            = (Real.sqrt n * Real.sqrt n) * (n : ℝ)⁻¹ * S n w := by ring
          _ = S n w := by rw [Real.mul_self_sqrt hn'.le, mul_inv_cancel₀ hn'.ne', one_mul]
      rw [he, abs_div, abs_of_pos hsq, lt_div_iff₀ hsq] at hbad
      exact hbad.le
    have hlim : Tendsto (fun n => ENNReal.ofReal (v / C n ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => v / C n ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (n := 2) two_ne_zero).comp hC)
      have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
      rw [ENNReal.ofReal_zero] at h2
      exact h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n => zero_le) hbound
  refine wp1_eventually ?_ (wp1_forall _ hcoord)
  filter_upwards [hC.eventually_ge_atTop 0] with n hn w hw
  exact (pi_norm_le_iff_of_nonneg hn).2 fun a => by rw [Real.norm_eq_abs]; exact hw a

theorem Lead_bounded' (hA3 : Case2Assumption3 E μ) (C : ℕ → ℝ) (hC : Tendsto C atTop atTop) :
    WithProbabilityOne μ (fun n w => ‖case2LeadingScore E n w‖ ≤ C n) := by
  obtain ⟨P⟩ := a3pack E μ hA3
  exact Lead_bounded E μ P C hC

end UnstructuredDemand.P7

-- ===== Solutions/P7/CSdet.lean =====


open Filter Topology Set Finset

namespace UnstructuredDemand.P7

variable {d : ℕ}

/-- The matrix `H` as a continuous linear map on `Vec d`. -/
noncomputable def matCLM (H : Mat d d) : Vec d →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin H)

lemma matCLM_apply (H : Mat d d) (v : Vec d) : matCLM H v = H.mulVec v := rfl

lemma clm_apply_eq_sum (T : Vec d →L[ℝ] Vec d) (v : Vec d) (a : Fin d) :
    T v a = ∑ b, v b * T (Pi.single b 1) a := by
  have hv : v = ∑ b, v b • (Pi.single b 1 : Vec d) := by
    ext c; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, Finset.sum_apply]

lemma opNorm_le_of_entries (T : Vec d →L[ℝ] Vec d) (η : ℝ) (hη : 0 ≤ η)
    (h : ∀ a b, |T (Pi.single b 1) a| ≤ η) : ‖T‖ ≤ d * η := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  rw [clm_apply_eq_sum, Real.norm_eq_abs]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc ∑ b, |v b * T (Pi.single b 1) a| ≤ ∑ _b : Fin d, ‖v‖ * η := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul]
        exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v b) (h a b)
          (abs_nonneg _) (norm_nonneg _)
    _ = d * η * ‖v‖ := by simp; ring

/-- Mean value bound: if the Jacobian of `φ` is entrywise `η`-close to `-H` on a convex
set, then `φ` is affine with slope `-H` up to `d η ‖y - x‖`. -/
lemma mvt_bound (φ : Vec d → Vec d) (Dφ : Vec d → (Vec d →L[ℝ] Vec d)) (H : Mat d d)
    (s : Set (Vec d)) (hs : Convex ℝ s) (hφ : ∀ g ∈ s, HasFDerivAt φ (Dφ g) g)
    (η : ℝ) (hη : 0 ≤ η) (hent : ∀ g ∈ s, ∀ a b, |Dφ g (Pi.single b 1) a + H a b| ≤ η)
    (x y : Vec d) (hx : x ∈ s) (hy : y ∈ s) :
    ‖φ y - φ x + H.mulVec (y - x)‖ ≤ d * η * ‖y - x‖ := by
  have := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := φ) (f' := Dφ)
    (φ := -matCLM H) (C := d * η) (fun g hg => (hφ g hg).hasFDerivWithinAt)
    (fun g hg => by
      rw [sub_neg_eq_add]
      refine opNorm_le_of_entries _ η hη fun a b => ?_
      have : (Dφ g + matCLM H) (Pi.single b 1) a = Dφ g (Pi.single b 1) a + H a b := by
        simp [matCLM_apply, Matrix.mulVec_single]
      rw [this]; exact hent g hg a b) hx hy
  simpa [matCLM_apply, sub_neg_eq_add] using this

lemma norm_sq_le_sum_sq (v : Vec d) : ‖v‖ ^ 2 ≤ ∑ b, v b ^ 2 := by
  have h : ‖v‖ ≤ Real.sqrt (∑ b, v b ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun b => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    exact Finset.single_le_sum (f := fun b => v b ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ b)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (∑ b, v b ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = ∑ b, v b ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun b _ => sq_nonneg _)

/-- The rank-one matrix `-e v' / (v'v)`, which maps `v` to `-e`. -/
noncomputable def rankOne (e v : Vec d) : Mat d d :=
  fun a b => -(e a * v b) / ∑ c, v c ^ 2

lemma rankOne_mulVec (e v : Vec d) (hv : v ≠ 0) : (rankOne e v).mulVec v = -e := by
  have hpos : 0 < ∑ c, v c ^ 2 := by
    obtain ⟨b, hb⟩ : ∃ b, v b ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun c => v c ^ 2)
      (fun c _ => sq_nonneg _) (Finset.mem_univ b))
  ext a
  simp only [Matrix.mulVec, dotProduct, rankOne, Pi.neg_apply]
  have : ∑ x, -(e a * v x) / (∑ c, v c ^ 2) * v x =
      (-(e a) * ∑ c, v c ^ 2) / ∑ c, v c ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun c _ => by ring
  rw [this, mul_div_assoc, div_self hpos.ne', mul_one]

lemma rankOne_entry_le (e v : Vec d) (hv : v ≠ 0) (K : ℝ) (he : ‖e‖ ≤ K * ‖v‖) (a b : Fin d) :
    |rankOne e v a b| ≤ K := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hs := norm_sq_le_sum_sq v
  have hpos : 0 < ∑ c, v c ^ 2 := lt_of_lt_of_le (by positivity) hs
  simp only [rankOne]
  rw [abs_div, abs_neg, abs_of_pos hpos, div_le_iff₀ hpos, abs_mul]
  have h1 : |e a| ≤ ‖e‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm e a
  have h2 : |v b| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v b
  have hK : 0 ≤ K := by
    by_contra h; push Not at h
    have : K * ‖v‖ < 0 := mul_neg_of_neg_of_pos h hvn
    linarith [norm_nonneg e]
  calc |e a| * |v b| ≤ (K * ‖v‖) * ‖v‖ :=
        mul_le_mul (h1.trans he) h2 (abs_nonneg _) (by positivity)
    _ = K * ‖v‖ ^ 2 := by ring
    _ ≤ K * ∑ c, v c ^ 2 := mul_le_mul_of_nonneg_left hs hK

end UnstructuredDemand.P7

-- ===== Solutions/P7/CS.lean =====


open Filter Topology Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace UnstructuredDemand.P7

variable {Ω : Type*} [MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}
variable (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) [IsProbabilityMeasure μ]

lemma DW_integrable (P : A3Pack E μ) (a : Fin dγ) (j : Fin J) (b : Fin dγ) :
    Integrable (fun w => DWsur P.N P.pFun E.γ0 (E.obsState 0 w) a j b) μ := by
  have hm := meas_DWsur P.N P.pFun P.hpm E.γ0 P.hγ0 a j b
  refine (P.hDW.integrable one_le_two).mono' (hm.comp (P.hobs 0)).aestronglyMeasurable ?_
  filter_upwards [P.good 0] with w hw
  rw [Real.norm_eq_abs, DWsur_eq P.N P.hNo P.pFun _ (hw.diffp P.hNo) (hw.diffWm P.hNo)
    E.γ0 P.hγ0 a j b]
  exact hw.bdW E.γ0 P.hγ0 a j b

lemma Q_integrable (P : A3Pack E μ) (a b : Fin dγ) :
    Integrable (fun w => Qsur P.N P.pFun E.γ0 (E.obsState 0 w) a b) μ := by
  have hm := meas_Qsur P.N P.pFun P.hpm E.γ0 P.hγ0 a b
  refine ((integrable_prod_of_memLp P.hDW P.hDσ).const_mul (J : ℝ)).mono'
    (hm.comp (P.hobs 0)).aestronglyMeasurable ?_
  filter_upwards [P.good 0] with w hw
  rw [Real.norm_eq_abs, Qsur_eq P.N P.hNo P.pFun _ (hw.diffp P.hNo) E.γ0 P.hγ0]
  exact hw.bound_Q P.hNo E.γ0 P.hγ0 a b

/-- The mean of the score derivative at `γ0` is `-H`. -/
lemma DS_mean (P : A3Pack E μ) (a b : Fin dγ) :
    ∫ w, DSsur P.N P.pFun E.γ0 (E.obsState 0 w, E.choice 0 w) a b ∂μ = -case2H E μ a b := by
  set F : Fin J → Vec dObs → ℝ := fun j y => DWsur P.N P.pFun E.γ0 y a j b with hF
  have hpt : (fun w => DSsur P.N P.pFun E.γ0 (E.obsState 0 w, E.choice 0 w) a b) =ᵐ[μ]
      fun w => ∑ j : Fin J, (F j (E.obsState 0 w) * E.choice 0 w j.castSucc -
          F j (E.obsState 0 w) * P.pFun E.γ0 (E.obsState 0 w) j.castSucc) -
        Qsur P.N P.pFun E.γ0 (E.obsState 0 w) a b := by
    filter_upwards [P.good 0] with w hw
    rw [DSsur_eq P.N P.hNo P.pFun _ (hw.diffp P.hNo) (hw.diff_sTil P.hNo) E.γ0 P.hγ0,
      hw.fderiv_sTil_apply P.hNo E.γ0 P.hγ0,
      Qsur_eq P.N P.hNo P.pFun _ (hw.diffp P.hNo) E.γ0 P.hγ0, Matrix.mul_apply,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hF]
    rw [DWsur_eq P.N P.hNo P.pFun _ (hw.diffp P.hNo) (hw.diffWm P.hNo) E.γ0 P.hγ0 a j b]
    ring
  have hFm : ∀ j, Measurable (F j) := fun j => meas_DWsur P.N P.pFun P.hpm E.γ0 P.hγ0 a j b
  have hFi : ∀ j, Integrable (fun w => F j (E.obsState 0 w)) μ := fun j =>
    DW_integrable E μ P a j b
  have hint1 : ∀ j : Fin J, Integrable (fun w => F j (E.obsState 0 w) *
      E.choice 0 w j.castSucc) μ := by
    intro j
    refine (hFi j).norm.mono' ((hFi j).aestronglyMeasurable.mul
        ((measurable_pi_apply _).comp (P.hch 0)).aestronglyMeasurable) ?_
    filter_upwards [P.good 0] with w hw
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    have h := hw.c01 j.castSucc
    simp only at h
    rcases h with h | h <;> simp [h]
  have hint2 : ∀ j : Fin J, Integrable (fun w => F j (E.obsState 0 w) *
      P.pFun E.γ0 (E.obsState 0 w) j.castSucc) μ := by
    intro j
    refine (hFi j).norm.mono' ((hFi j).aestronglyMeasurable.mul
        (((measurable_pi_apply _).comp (P.hpm _ P.hγ0)).comp (P.hobs 0)).aestronglyMeasurable) ?_
    filter_upwards [P.good 0] with w hw
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    obtain ⟨h1, h2⟩ := hw.p0_bounds P.hγ0 j.castSucc
    simp only at h1 h2
    rw [Real.norm_eq_abs, abs_of_pos h1]; exact h2
  have hsumi : Integrable (fun w => ∑ j : Fin J, (F j (E.obsState 0 w) * E.choice 0 w j.castSucc -
      F j (E.obsState 0 w) * P.pFun E.γ0 (E.obsState 0 w) j.castSucc)) μ :=
    integrable_finset_sum _ fun j _ => (hint1 j).sub (hint2 j)
  rw [integral_congr_ae hpt, integral_sub hsumi (Q_integrable E μ P a b)]
  have hsum := integral_finsetSum (μ := μ) (Finset.univ : Finset (Fin J))
    (f := fun j w => F j (E.obsState 0 w) * E.choice 0 w j.castSucc -
        F j (E.obsState 0 w) * P.pFun E.γ0 (E.obsState 0 w) j.castSucc)
    (fun j _ => (hint1 j).sub (hint2 j))
  rw [hsum]
  have hzero : ∑ j : Fin J, ∫ w, (F j (E.obsState 0 w) * E.choice 0 w j.castSucc -
      F j (E.obsState 0 w) * P.pFun E.γ0 (E.obsState 0 w) j.castSucc) ∂μ = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_sub (hint1 j) (hint2 j), cond_mean E μ P 0 _ (hFm j) (hFi j) j.castSucc, sub_self]
  rw [hzero, zero_sub, H_eq E P.pFun P.hrep]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [P.good 0] with w hw
  rw [Qsur_eq P.N P.hNo P.pFun _ (hw.diffp P.hNo) E.γ0 P.hγ0]

/-- Uniform convergence of the averaged score derivative near `γ0`. -/
lemma DS_ulln (P : A3Pack E μ) (a b : Fin dγ) (η : ℝ) (hη : 0 < η) :
    ∃ δ > 0, WithProbabilityOne μ (fun n w => ∀ g, ‖g - E.γ0‖ < δ →
      |(n : ℝ)⁻¹ * ∑ i ∈ range n, DSsur P.N P.pFun g (E.obsState i w, E.choice i w) a b +
        case2H E μ a b| ≤ η) := by
  set ξ : ℕ → Ω → Vec dObs × Vec (J + 1) := fun i w => (E.obsState i w, E.choice i w)
  set Φ : Vec dγ → Vec dObs × Vec (J + 1) → ℝ := fun g x => DSsur P.N P.pFun g x a b
  have hΦm : ∀ g ∈ P.N, Measurable (Φ g) := fun g hg =>
    meas_DSsur P.N P.pFun P.hpm g hg a b
  have hDWi := P.hDW.integrable one_le_two
  have hprod := integrable_prod_of_memLp P.hDW P.hDσ
  have hD : Integrable (fun w => (J : ℝ) * (P.DW 0 w * (1 + P.Dσ 0 w) + P.DW 0 w * P.Dσ 0 w)) μ := by
    have h := ((hDWi.add hprod).add hprod).const_mul (J : ℝ)
    refine h.congr (Eventually.of_forall fun w => ?_)
    simp only [Pi.add_apply]; ring
  have hcont : ∀ i, ∀ᵐ w ∂μ, ContinuousOn (fun g => Φ g (ξ i w)) P.N := by
    intro i
    filter_upwards [P.good i] with w hw
    refine (hw.cont_DS P.hNo a b).congr fun g hg => ?_
    simp only [Φ, ξ]
    rw [DSsur_eq P.N P.hNo P.pFun _ (hw.diffp P.hNo) (hw.diff_sTil P.hNo) g hg]
  have hbound : ∀ᵐ w ∂μ, ∀ g ∈ P.N, |Φ g (ξ 0 w)| ≤
      (J : ℝ) * (P.DW 0 w * (1 + P.Dσ 0 w) + P.DW 0 w * P.Dσ 0 w) := by
    filter_upwards [P.good 0] with w hw g hg
    simp only [Φ, ξ]
    rw [DSsur_eq P.N P.hNo P.pFun _ (hw.diffp P.hNo) (hw.diff_sTil P.hNo) g hg]
    exact hw.bound_DS P.hNo g hg a b
  obtain ⟨δ, hδ, hU⟩ := local_ulln μ ξ P.hξm P.hind P.hid P.N P.hNo E.γ0 P.hγ0 Φ hΦm _ hD
    hcont hbound η hη
  refine ⟨δ, hδ, wp1_mono (fun n w h g hg => ?_) hU⟩
  have := h g hg
  rw [DS_mean E μ P a b, sub_neg_eq_add] at this
  exact this

/-- Score expansion (Lemma 2 without the Gaussian limit). -/
theorem score_expansion (P : A3Pack E μ)
    (hγ : ∀ ε > 0, WithProbabilityOne μ (fun n w => ‖E.γHat n w - E.γ0‖ < ε)) :
    ∃ (r : ℕ → Ω → Vec dγ) (R : ℕ → Ω → Mat dγ dγ),
      (∀ ε > 0, WithProbabilityOne μ (fun n w => ‖r n w‖ < ε)) ∧
      (∀ a b, ∀ ε > 0, WithProbabilityOne μ (fun n w => |R n w a b| < ε)) ∧
      ∀ (n : ℕ) w, (Real.sqrt n) • case2Score E n w = case2LeadingScore E n w + r n w -
        Matrix.mulVec (case2H E μ + R n w) ((Real.sqrt n) • (E.γHat n w - E.γ0)) := by
  classical
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 P.hNo E.γ0 P.hγ0
  set H := case2H E μ with hHdef
  set v : ℕ → Ω → Vec dγ := fun n w => Real.sqrt n • (E.γHat n w - E.γ0) with hv
  set e : ℕ → Ω → Vec dγ := fun n w =>
    Real.sqrt n • case2Score E n w - case2LeadingScore E n w + H.mulVec (v n w) with he
  set G : ℕ → Ω → Prop := fun n w =>
    (∀ i, GoodObs P.N E.γ0 P.pFun (E.obsState i w, E.choice i w) (P.DW i w) (P.Dσ i w)) ∧
      ‖E.γHat n w - E.γ0‖ < ρ with hG
  set R : ℕ → Ω → Mat dγ dγ := fun n w =>
    if G n w ∧ v n w ≠ 0 then rankOne (e n w) (v n w) else 0 with hR
  set r : ℕ → Ω → Vec dγ := fun n w => e n w + (R n w).mulVec (v n w) with hr
  set φ : ℕ → Ω → Vec dγ → Vec dγ := fun n w g =>
    vecMean (fun i : Fin n => sTil P.pFun g (E.obsState i w, E.choice i w)) with hφ
  -- on the good event the error is `√n (φ(γ̂) - φ(γ0) + H(γ̂ - γ0))`
  have hepsi : ∀ n w, G n w → e n w =
      Real.sqrt n • (φ n w (E.γHat n w) - φ n w E.γ0 + H.mulVec (E.γHat n w - E.γ0)) := by
    intro n w ⟨hgood, hnear⟩
    have hγN : E.γHat n w ∈ Metric.ball E.γ0 ρ := by
      rw [Metric.mem_ball, dist_eq_norm]; exact hnear
    have hS : case2Score E n w = φ n w (E.γHat n w) := by
      rw [Score_eq E P.pFun P.hrep]
      simp only [hφ]
      congr 1
      funext i
      have hpos := (hgood i).pos P.hNo (Metric.ball E.γ0 ρ) Metric.isOpen_ball
        (convex_ball _ _) hball (Metric.mem_ball_self hρ) _ hγN
      exact (hgood i).score_eq P.hNo _ (hball hγN) hpos
    have hL : case2LeadingScore E n w = Real.sqrt n • φ n w E.γ0 := by
      rw [Lead_eq E P.pFun P.hrep]
    simp only [he, hv, hS, hL]
    rw [Matrix.mulVec_smul, smul_add, smul_sub]
  have hidentity : ∀ (n : ℕ) w, (Real.sqrt n) • case2Score E n w = case2LeadingScore E n w + r n w -
      Matrix.mulVec (H + R n w) ((Real.sqrt n) • (E.γHat n w - E.γ0)) := by
    intro n w
    show _ = _ + (e n w + (R n w).mulVec (v n w)) - (H + R n w).mulVec (v n w)
    simp only [he, Matrix.add_mulVec]
    abel
  -- r vanishes on the good event
  have hr0 : ∀ n w, G n w → r n w = 0 := by
    intro n w hGnw
    by_cases hv0 : v n w = 0
    · have hR0 : R n w = 0 := by simp only [hR]; rw [if_neg (fun h => h.2 hv0)]
      simp only [hr, hR0, Matrix.zero_mulVec, add_zero, hepsi n w hGnw]
      have : Real.sqrt n • (E.γHat n w - E.γ0) = 0 := hv0
      rcases smul_eq_zero.1 this with h | h
      · rw [h, zero_smul]
      · rw [sub_eq_zero] at h
        rw [h, sub_self, sub_self, Matrix.mulVec_zero, add_zero, smul_zero]
    · have hR1 : R n w = rankOne (e n w) (v n w) := by
        simp only [hR]; rw [if_pos ⟨hGnw, hv0⟩]
      simp only [hr, hR1, rankOne_mulVec _ _ hv0, add_neg_cancel]
  have hGw : WithProbabilityOne μ G := by
    have h1 := wp1_ae (μ := μ) (ae_all_iff.2 P.good)
    exact wp1_and h1 (hγ ρ hρ)
  refine ⟨r, R, fun ε hε => wp1_mono (fun n w hGnw => ?_) hGw, ?_, hidentity⟩
  · rw [hr0 n w hGnw, norm_zero]; exact hε
  intro a b ε hε
  set η : ℝ := ε / (2 * ((dγ : ℝ) + 1)) with hη
  have hηpos : 0 < η := by positivity
  have hU : ∀ ab : Fin dγ × Fin dγ, ∃ δ > 0, WithProbabilityOne μ (fun n w => ∀ g,
      ‖g - E.γ0‖ < δ → |(n : ℝ)⁻¹ * ∑ i ∈ range n,
        DSsur P.N P.pFun g (E.obsState i w, E.choice i w) ab.1 ab.2 + H ab.1 ab.2| ≤ η) :=
    fun ab => DS_ulln E μ P ab.1 ab.2 η hηpos
  choose δ hδ hUw using hU
  have hall := wp1_and hGw (wp1_and (wp1_forall _ fun ab => hγ (δ ab) (hδ ab))
    (wp1_forall _ hUw))
  refine wp1_mono (fun n w ⟨hGnw, hnearδ, hUnw⟩ => ?_) hall
  by_cases hv0 : v n w = 0
  · have hR0 : R n w = 0 := by simp only [hR]; rw [if_neg (fun h => h.2 hv0)]
    rw [hR0]; simpa using hε
  have hR1 : R n w = rankOne (e n w) (v n w) := by
    simp only [hR]; rw [if_pos ⟨hGnw, hv0⟩]
  rw [hR1]
  obtain ⟨hgood, hnear⟩ := hGnw
  -- mean value bound on the segment
  set s : Set (Vec dγ) := segment ℝ E.γ0 (E.γHat n w) with hs
  have hseg : ∀ g ∈ s, ‖g - E.γ0‖ ≤ ‖E.γHat n w - E.γ0‖ := by
    intro g hg
    have hsub := (convex_closedBall E.γ0 ‖E.γHat n w - E.γ0‖).segment_subset
      (Metric.mem_closedBall_self (norm_nonneg _))
      (by rw [Metric.mem_closedBall, dist_eq_norm])
    have := hsub hg
    rwa [Metric.mem_closedBall, dist_eq_norm] at this
  have hsN : ∀ g ∈ s, g ∈ P.N := fun g hg => hball (by
    rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_le_of_lt (hseg g hg) hnear)
  set Dφ : Vec dγ → (Vec dγ →L[ℝ] Vec dγ) := fun g =>
    ((n : ℝ)⁻¹) • ∑ i : Fin n, fderiv ℝ (fun g => sTil P.pFun g (E.obsState i w, E.choice i w)) g
    with hDφ
  have hφd : ∀ g ∈ s, HasFDerivAt (φ n w) (Dφ g) g := by
    intro g hg
    have h1 : HasFDerivAt (fun g => ∑ i : Fin n, sTil P.pFun g (E.obsState i w, E.choice i w))
        (∑ i : Fin n, fderiv ℝ (fun g => sTil P.pFun g (E.obsState i w, E.choice i w)) g) g :=
      HasFDerivAt.fun_sum fun i _ => ((hgood i).diff_sTil P.hNo g (hsN g hg)).hasFDerivAt
    exact h1.const_smul ((n : ℝ)⁻¹)
  have hent : ∀ g ∈ s, ∀ a' b', |Dφ g (Pi.single b' 1) a' + H a' b'| ≤ η := by
    intro g hg a' b'
    have hU' := hUnw (a', b') g (lt_of_le_of_lt (hseg g hg) (hnearδ (a', b')))
    have hval : Dφ g (Pi.single b' 1) a' = (n : ℝ)⁻¹ * ∑ i ∈ range n,
        DSsur P.N P.pFun g (E.obsState i w, E.choice i w) a' b' := by
      simp only [hDφ, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
        Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range
        (fun i => DSsur P.N P.pFun g (E.obsState i w, E.choice i w) a' b')]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [DSsur_eq P.N P.hNo P.pFun _ ((hgood i).diffp P.hNo) ((hgood i).diff_sTil P.hNo) g
        (hsN g hg)]
    rw [hval]; exact hU'
  have hmvt := mvt_bound (φ n w) Dφ H s (convex_segment _ _) hφd η hηpos.le hent E.γ0
    (E.γHat n w) (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  have hebound : ‖e n w‖ ≤ (dγ * η) * ‖v n w‖ := by
    rw [hepsi n w ⟨hgood, hnear⟩, norm_smul, hv]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt n * ‖φ n w (E.γHat n w) - φ n w E.γ0 + H.mulVec (E.γHat n w - E.γ0)‖
        ≤ Real.sqrt n * (dγ * η * ‖E.γHat n w - E.γ0‖) :=
          mul_le_mul_of_nonneg_left hmvt (Real.sqrt_nonneg _)
      _ = dγ * η * (Real.sqrt n * ‖E.γHat n w - E.γ0‖) := by ring
  have hle := rankOne_entry_le (e n w) (v n w) hv0 _ hebound a b
  have hK : (dγ : ℝ) * η < ε := by
    rw [hη]
    have h1 : (0 : ℝ) < (dγ : ℝ) + 1 := by positivity
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  exact lt_of_le_of_lt hle hK

theorem score_expansion' (hA3 : Case2Assumption3 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0) (fun _ ↦ 1)) :
    ∃ (r : ℕ → Ω → Vec dγ) (R : ℕ → Ω → Mat dγ dγ),
      StochLittleO μ r (fun _ ↦ 1) ∧ StochLittleOMatrix μ R (fun _ ↦ 1) ∧
      ∀ (n : ℕ) w, (Real.sqrt n) • case2Score E n w = case2LeadingScore E n w + r n w -
        Matrix.mulVec (case2H E μ + R n w) ((Real.sqrt n) • (E.γHat n w - E.γ0)) := by
  obtain ⟨P⟩ := a3pack E μ hA3
  obtain ⟨r, R, hr, hR, hid⟩ := score_expansion E μ P ((stochLittleO_one_iff (μ := μ) _).1 hγ)
  refine ⟨r, R, (stochLittleO_one_iff (μ := μ) _).2 hr, fun a b =>
    (stochLittleO_one_iff (μ := μ) _).2 fun ε hε => ?_, hid⟩
  simpa [Real.norm_eq_abs] using hR a b ε hε

end UnstructuredDemand.P7

-- ===== Solutions/P7/CSsol.lean =====


open Filter MeasureTheory

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (dγ J dθ de dObs : ℕ)
    (E : UnstructuredDemand.Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (hA3 : UnstructuredDemand.Case2Assumption3 E μ)
    (hγ : UnstructuredDemand.StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0) (fun _ ↦ 1)) :
    ∃ (r : ℕ → Ω → UnstructuredDemand.Vec dγ) (R : ℕ → Ω → UnstructuredDemand.Mat dγ dγ),
      UnstructuredDemand.StochLittleO μ r (fun _ ↦ 1) ∧
      UnstructuredDemand.StochLittleOMatrix μ R (fun _ ↦ 1) ∧
      ∀ (n : ℕ) w, (Real.sqrt n) • UnstructuredDemand.case2Score E n w =
        UnstructuredDemand.case2LeadingScore E n w + r n w -
          Matrix.mulVec (UnstructuredDemand.case2H E μ + R n w)
            ((Real.sqrt n) • (E.γHat n w - E.γ0)) :=
  UnstructuredDemand.P7.score_expansion' E μ hA3 hγ

