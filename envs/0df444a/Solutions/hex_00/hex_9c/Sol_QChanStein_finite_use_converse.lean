-- Prove2me | solution 1 for QChanStein.finite_use_converse
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:52:18.4948+00:00
-- url     : https://prove2.me/submissions/9395c13b-3d2d-4ed5-a088-a4e1de45cfd1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_5d.hex_1d.Thm_QChanStein_weighted_score_bound
import Theorems.hex_7f.hex_55.Thm_QChanStein_renyi_score_bound

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

open QChanStein
open RegChannelRenyi

namespace W3FUC

/-! ## Positive semidefiniteness of product (tensor-type) matrices -/

lemma prod_posSemidef {X ι κ : Type*} [Fintype X] [DecidableEq X] (s : Finset κ)
    (J : κ → Matrix ι ι ℂ) (hJ : ∀ i, (J i).PosSemidef) (f : κ → X → ι) :
    (Matrix.of fun (p q : X) => ∏ i ∈ s, J i (f i p) (f i q)).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (1 : Matrix Unit Unit ℂ).PosSemidef := PosSemidef.one
    have := h1.submatrix (fun _ : X => ())
    have heq : (Matrix.of fun (p q : X) => ∏ i ∈ (∅ : Finset κ), J i (f i p) (f i q)) =
        (1 : Matrix Unit Unit ℂ).submatrix (fun _ : X => ()) (fun _ : X => ()) := by
      ext p q; simp
    rw [heq]; exact this
  | insert a s ha ih =>
    have hA := (hJ a).submatrix (f a)
    have := hA.hadamard ih
    have heq : (Matrix.of fun (p q : X) => ∏ i ∈ insert a s, J i (f i p) (f i q)) =
        (J a).submatrix (f a) (f a) ⊙ (Matrix.of fun (p q : X) => ∏ i ∈ s, J i (f i p) (f i q)) := by
      ext p q; simp [Finset.prod_insert ha, Matrix.hadamard]
    rw [heq]; exact this

lemma choiAB_posSemidef {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (C : MatrixMap a b ℂ) (hC : C.IsCompletelyPositive) : (choiAB C).PosSemidef := by
  have h := (MatrixMap.choi_PSD_iff_CP_map C).1 hC
  have := h.submatrix (fun p : a × b => (p.2, p.1))
  exact this

lemma choiPow_posSemidef {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (C : MatrixMap a b ℂ) (hC : C.IsCompletelyPositive) (n : ℕ) :
    (choiPow C n).PosSemidef := by
  have := prod_posSemidef (X := Idx a b n) (Finset.univ : Finset (Fin n)) (fun _ => choiAB C)
    (fun _ => choiAB_posSemidef C hC) (fun i p => (p.1 i, p.2 i))
  exact this

lemma re_trace_mul_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  open scoped MatrixOrder in
  obtain ⟨c, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have h1 : (A * (star c * c)).trace = (c * A * cᴴ).trace := by
    rw [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [h1]
  have := (hA.mul_mul_conjTranspose_same c).trace_nonneg
  exact (Complex.nonneg_iff.1 this).1

/-! ## Domination under kernel inclusion -/

lemma dominate {ι : Type*} [Fintype ι] [DecidableEq ι] (P Q : Matrix ι ι ℂ) (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) (hker : ∀ v, Q *ᵥ v = 0 → P *ᵥ v = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ((c : ℂ) • Q - P).PosSemidef := by
  classical
  have hQh := hQ.isHermitian
  set u := hQh.eigenvectorUnitary with hu
  set U : Matrix ι ι ℂ := (u : Matrix ι ι ℂ) with hUdef
  set μ := hQh.eigenvalues with hμ
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem u.2
  have hUU' : U * star U = 1 := Unitary.mul_star_self_of_mem u.2
  have hD : star U * Q * U = diagonal (fun i => (μ i : ℂ)) := by
    have := hQh.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at this
    have e : (diagonal (fun i => (μ i : ℂ))) = diagonal (Complex.ofReal ∘ hQh.eigenvalues) := rfl
    rw [e]
    simpa [hUdef, hu] using this
  set P' := star U * P * U with hP'def
  have hP' : P'.PosSemidef := by
    have := hP.mul_mul_conjTranspose_same (star U)
    rw [← star_eq_conjTranspose, star_star] at this
    exact this
  have hQU : Q * U = U * diagonal (fun i => (μ i : ℂ)) := by
    rw [← hD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
  have hcol : ∀ i j, μ j = 0 → P' i j = 0 := by
    intro i j hj
    have hQe : Q *ᵥ (U *ᵥ Pi.single j 1) = 0 := by
      rw [Matrix.mulVec_mulVec, hQU, ← Matrix.mulVec_mulVec]
      have : diagonal (fun i => (μ i : ℂ)) *ᵥ Pi.single j 1 = 0 := by
        ext k
        simp only [Matrix.mulVec_diagonal, Pi.single_apply, Pi.zero_apply]
        split_ifs with h
        · subst h; simp [hj]
        · simp
      rw [this, Matrix.mulVec_zero]
    have hPe := hker _ hQe
    have hP'e : P' *ᵥ Pi.single j 1 = 0 := by
      rw [hP'def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPe, Matrix.mulVec_zero]
    have := congrFun hP'e i
    simpa [Matrix.mulVec_single] using this
  have hrow : ∀ i j, μ i = 0 → P' i j = 0 := by
    intro i j hi
    have := congrFun (congrFun hP'.isHermitian.eq i) j
    rw [conjTranspose_apply, hcol j i hi, star_zero] at this
    exact this.symm
  have hμnn : ∀ i, 0 ≤ μ i := fun i => hQ.eigenvalues_nonneg i
  have hQrec : Q = U * diagonal (fun i => (μ i : ℂ)) * star U := by
    rw [← hQU, Matrix.mul_assoc, hUU', Matrix.mul_one]
  have hPrec : P = U * P' * star U := by
    rw [hP'def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU', Matrix.one_mul, Matrix.mul_assoc,
      hUU', Matrix.mul_one]
  set S := Finset.univ.filter (fun i => μ i ≠ 0) with hSdef
  by_cases hS : S.Nonempty
  · set m := S.inf' hS μ with hmdef
    have hm : 0 < m := by
      rw [hmdef, Finset.lt_inf'_iff]
      intro i hi
      rw [hSdef, Finset.mem_filter] at hi
      exact lt_of_le_of_ne (hμnn i) (Ne.symm hi.2)
    set Cs := ∑ i, ∑ j, ‖P' i j‖ with hCs
    have hCs0 : 0 ≤ Cs := by positivity
    refine ⟨Cs / m, by positivity, ?_⟩
    have hinner : ((((Cs / m : ℝ) : ℂ) • diagonal (fun i => (μ i : ℂ))) - P').PosSemidef := by
      rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun y => ?_⟩
      · refine IsHermitian.sub ?_ hP'.isHermitian
        unfold IsHermitian
        ext i j
        simp only [conjTranspose_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
        split_ifs with h1 h2 h2
        · subst h1; simp [Complex.conj_ofReal]
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · simp
      · have hsplit : star y ⬝ᵥ ((((Cs / m : ℝ) : ℂ) • diagonal (fun i => (μ i : ℂ)) - P') *ᵥ y) =
            ((Cs / m : ℝ) : ℂ) * (star y ⬝ᵥ (diagonal (fun i => (μ i : ℂ)) *ᵥ y)) -
              star y ⬝ᵥ (P' *ᵥ y) := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        have hd : star y ⬝ᵥ (diagonal (fun i => (μ i : ℂ)) *ᵥ y) =
            ((∑ i, μ i * ‖y i‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
          push_cast
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_left_comm, ← Complex.conj_mul']
          rfl
        set s := ∑ i ∈ S, ‖y i‖ ^ 2 with hs
        have hs0 : 0 ≤ s := by positivity
        have hpos := hP'.dotProduct_mulVec_nonneg y
        rw [Complex.nonneg_iff] at hpos
        set z := star y ⬝ᵥ (P' *ᵥ y) with hz
        have hterm : ∀ i j, ‖y i‖ * (‖P' i j‖ * ‖y j‖) ≤ ‖P' i j‖ * s := by
          intro i j
          by_cases hi : μ i = 0
          · rw [hrow i j hi]; simp
          by_cases hj : μ j = 0
          · rw [hcol i j hj]; simp
          have hiS : i ∈ S := by rw [hSdef, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hi⟩
          have hjS : j ∈ S := by rw [hSdef, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hj⟩
          have hyi : ‖y i‖ ^ 2 ≤ s :=
            Finset.single_le_sum (f := fun k => ‖y k‖ ^ 2) (fun k _ => by positivity) hiS
          have hyj : ‖y j‖ ^ 2 ≤ s :=
            Finset.single_le_sum (f := fun k => ‖y k‖ ^ 2) (fun k _ => by positivity) hjS
          have hyy : ‖y i‖ * ‖y j‖ ≤ s := by nlinarith [sq_nonneg (‖y i‖ - ‖y j‖)]
          have := mul_le_mul_of_nonneg_left hyy (norm_nonneg (P' i j))
          nlinarith [norm_nonneg (P' i j), norm_nonneg (y i), norm_nonneg (y j)]
        have hzb : z.re ≤ Cs * s := by
          have h1 : z.re ≤ ‖z‖ := Complex.re_le_norm z
          have h2 : ‖z‖ ≤ ∑ i, ∑ j, ‖P' i j‖ * s := by
            rw [hz]
            simp only [dotProduct, mulVec, Pi.star_apply]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [norm_mul, norm_star]
            calc ‖y i‖ * ‖∑ j, P' i j * y j‖ ≤ ‖y i‖ * ∑ j, ‖P' i j * y j‖ :=
                  mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
              _ = ∑ j, ‖y i‖ * (‖P' i j‖ * ‖y j‖) := by
                  rw [Finset.mul_sum]; simp only [norm_mul]
              _ ≤ ∑ j, ‖P' i j‖ * s := Finset.sum_le_sum fun j _ => hterm i j
          rw [hCs, Finset.sum_mul]
          simp_rw [Finset.sum_mul]
          linarith
        have hms : m * s ≤ ∑ i, μ i * ‖y i‖ ^ 2 := by
          calc m * s = ∑ i ∈ S, m * ‖y i‖ ^ 2 := by rw [hs, Finset.mul_sum]
            _ ≤ ∑ i ∈ S, μ i * ‖y i‖ ^ 2 := by
                refine Finset.sum_le_sum fun i hi => ?_
                exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ hi) (by positivity)
            _ ≤ ∑ i, μ i * ‖y i‖ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun i _ _ => mul_nonneg (hμnn i) (by positivity))
        rw [hsplit, hd, Complex.nonneg_iff]
        constructor
        · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero]
          have : Cs * s ≤ Cs / m * ∑ i, μ i * ‖y i‖ ^ 2 := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hm]
            nlinarith
          linarith
        · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, zero_mul, add_zero, zero_sub]
          linarith [hpos.2]
    have := hinner.mul_mul_conjTranspose_same U
    rw [← star_eq_conjTranspose] at this
    convert this using 1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← hQrec, ← hPrec]
  · refine ⟨0, le_rfl, ?_⟩
    have hall : ∀ i, μ i = 0 := by
      intro i
      by_contra h
      exact hS ⟨i, by rw [hSdef, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h⟩⟩
    have hP'0 : P' = 0 := by
      ext i j; exact hcol i j (hall j)
    have hP0 : P = 0 := by rw [hPrec, hP'0, Matrix.mul_zero, Matrix.zero_mul]
    rw [hP0]
    simpa using PosSemidef.zero

lemma prod_sub_posSemidef {X ι κ : Type*} [Fintype X] [DecidableEq X] (s : Finset κ)
    (J K : Matrix ι ι ℂ) (hJ : J.PosSemidef) (hK : K.PosSemidef) (hJK : (K - J).PosSemidef)
    (f : κ → X → ι) :
    ((Matrix.of fun (p q : X) => ∏ i ∈ s, K (f i p) (f i q)) -
      (Matrix.of fun (p q : X) => ∏ i ∈ s, J (f i p) (f i q))).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : ((Matrix.of fun (p q : X) => ∏ i ∈ (∅ : Finset κ), K (f i p) (f i q)) -
        (Matrix.of fun (p q : X) => ∏ i ∈ (∅ : Finset κ), J (f i p) (f i q))) = 0 := by
      ext p q; simp
    rw [heq]; exact PosSemidef.zero
  | insert a s ha ih =>
    have hA := prod_posSemidef s (fun _ => K) (fun _ => hK) f
    have h1 := (hJK.submatrix (f a)).hadamard hA
    have h2 := (hJ.submatrix (f a)).hadamard ih
    have heq : ((Matrix.of fun (p q : X) => ∏ i ∈ insert a s, K (f i p) (f i q)) -
        (Matrix.of fun (p q : X) => ∏ i ∈ insert a s, J (f i p) (f i q))) =
        (K - J).submatrix (f a) (f a) ⊙ (Matrix.of fun (p q : X) => ∏ i ∈ s, K (f i p) (f i q)) +
        J.submatrix (f a) (f a) ⊙ ((Matrix.of fun (p q : X) => ∏ i ∈ s, K (f i p) (f i q)) -
          (Matrix.of fun (p q : X) => ∏ i ∈ s, J (f i p) (f i q))) := by
      ext p q
      simp only [Finset.prod_insert ha, Matrix.sub_apply, Matrix.of_apply, Matrix.add_apply,
        Matrix.hadamard_apply, Matrix.submatrix_apply]
      ring
    rw [heq]
    exact h1.add h2

lemma choi_dominate {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) (hsupp : SuppLE (choi N) (choi M)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, (((c ^ n : ℝ) : ℂ) • choiPow M n - choiPow N n).PosSemidef := by
  have hNp := (MatrixMap.choi_PSD_iff_CP_map N).1 hN.1
  have hMp := (MatrixMap.choi_PSD_iff_CP_map M).1 hM.1
  obtain ⟨c, hc, hdom⟩ := dominate (choi N) (choi M) hNp hMp hsupp
  refine ⟨c, hc, fun n => ?_⟩
  have hK : (((c : ℝ) : ℂ) • choiAB M).PosSemidef := by
    have := (choiAB_posSemidef M hM.1).smul (show (0 : ℂ) ≤ ((c : ℝ) : ℂ) from by exact_mod_cast hc)
    exact this
  have hJK : ((((c : ℝ) : ℂ) • choiAB M) - choiAB N).PosSemidef := by
    have := hdom.submatrix (fun p : a × b => (p.2, p.1))
    exact this
  have h := prod_sub_posSemidef (X := Idx a b n) (Finset.univ : Finset (Fin n)) (choiAB N)
    (((c : ℝ) : ℂ) • choiAB M) (choiAB_posSemidef N hN.1) hK hJK (fun i p => (p.1 i, p.2 i))
  have heq : (((c ^ n : ℝ) : ℂ) • choiPow M n - choiPow N n) =
      ((Matrix.of fun (p q : Idx a b n) => ∏ i : Fin n, (((c : ℝ) : ℂ) • choiAB M) (p.1 i, p.2 i) (q.1 i, q.2 i)) -
        (Matrix.of fun (p q : Idx a b n) => ∏ i : Fin n, choiAB N (p.1 i, p.2 i) (q.1 i, q.2 i))) := by
    ext p q
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, choiPow, prodChoi,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  rw [heq]
  exact h

lemma accProb_nonneg {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (C : MatrixMap a b ℂ) (hC : IsCPTP C) (n : ℕ) (T : Matrix (Idx a b n) (Idx a b n) ℂ)
    (hT : T.PosSemidef) : 0 ≤ accProb C n T :=
  re_trace_mul_nonneg T _ hT (choiPow_posSemidef C hC.1 n)

lemma accProb_le_dom {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (N M : MatrixMap a b ℂ) (n : ℕ) (T : Matrix (Idx a b n) (Idx a b n) ℂ) (hT : T.PosSemidef)
    (c : ℝ) (hdom : (((c ^ n : ℝ) : ℂ) • choiPow M n - choiPow N n).PosSemidef) :
    accProb N n T ≤ c ^ n * accProb M n T := by
  have h := re_trace_mul_nonneg T _ hT hdom
  unfold accProb
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, Complex.sub_re,
    smul_eq_mul, Complex.re_ofReal_mul] at h
  linarith

/-! ## Scalar inequalities -/

lemma scalar_young (p Kr θ A B : ℝ) (hp : 1 < p) (hKr : 0 ≤ Kr) (hθ : 0 < θ) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (h : A ^ p ≤ Kr * B ^ (p - 1)) :
    A - (p - 1) / (p * θ) * B ≤ 1 / p * Kr * θ ^ (p - 1) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hA' : A ≤ (Kr * B ^ (p - 1)) ^ p⁻¹ := by
    have h1 : (A ^ p) ^ p⁻¹ ≤ (Kr * B ^ (p - 1)) ^ p⁻¹ :=
      Real.rpow_le_rpow (Real.rpow_nonneg hA _) h (by positivity)
    rwa [Real.rpow_rpow_inv hA hp0.ne'] at h1
  have hw : 1 / p + (p - 1) / p = 1 := by field_simp; ring
  have amgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / p) (w₂ := (p - 1) / p)
    (p₁ := Kr * θ ^ (p - 1)) (p₂ := B / θ) (by positivity) (by positivity) (by positivity)
    (by positivity) hw
  have key : (Kr * B ^ (p - 1)) ^ p⁻¹ = (Kr * θ ^ (p - 1)) ^ (1 / p) * (B / θ) ^ ((p - 1) / p) := by
    rw [Real.mul_rpow hKr (by positivity), Real.mul_rpow hKr (by positivity),
      Real.div_rpow hB hθ.le, ← Real.rpow_mul hB, ← Real.rpow_mul hθ.le, one_div]
    have e : (p - 1) * p⁻¹ = (p - 1) / p := by ring
    rw [e]
    field_simp
  have hlin : (p - 1) / p * (B / θ) = (p - 1) / (p * θ) * B := by
    field_simp
  rw [key] at hA'
  have : A ≤ 1 / p * (Kr * θ ^ (p - 1)) + (p - 1) / (p * θ) * B := by linarith
  have e2 : 1 / p * (Kr * θ ^ (p - 1)) = 1 / p * Kr * θ ^ (p - 1) := by ring
  linarith

lemma scalar_opt (p G A B : ℝ) (hp : 1 < p) (hG : 0 < G) (hA : 0 ≤ A) (hB : 0 < B)
    (h : ∀ θ : ℝ, 0 < θ → A ≤ (p - 1) / (p * θ) * B + 1 / p * G * θ ^ (p - 1)) :
    A ^ p ≤ G * B ^ (p - 1) := by
  have hp0 : 0 < p := by linarith
  set β := B ^ p⁻¹ with hβ
  set γ := G ^ p⁻¹ with hγ
  have hβpos : 0 < β := Real.rpow_pos_of_pos hB _
  have hγpos : 0 < γ := Real.rpow_pos_of_pos hG _
  have hBβ : B = β ^ p := (Real.rpow_inv_rpow hB.le hp0.ne').symm
  have hGγ : G = γ ^ p := (Real.rpow_inv_rpow hG.le hp0.ne').symm
  have hb := h (β / γ) (div_pos hβpos hγpos)
  have e1 : β ^ (p - 1) = β ^ p / β := Real.rpow_sub_one hβpos.ne' p
  have e2 : γ ^ (p - 1) = γ ^ p / γ := Real.rpow_sub_one hγpos.ne' p
  have e3 : (β / γ) ^ (p - 1) = β ^ (p - 1) / γ ^ (p - 1) := Real.div_rpow hβpos.le hγpos.le _
  have hβp1 : 0 < β ^ (p - 1) := Real.rpow_pos_of_pos hβpos _
  have hγp1 : 0 < γ ^ (p - 1) := Real.rpow_pos_of_pos hγpos _
  have hX : (p - 1) / (p * (β / γ)) * B + 1 / p * G * (β / γ) ^ (p - 1) = γ * β ^ (p - 1) := by
    rw [e3]
    have hBe : B = β * β ^ (p - 1) := by rw [e1, hBβ]; field_simp
    have hGe : G = γ * γ ^ (p - 1) := by rw [e2, hGγ]; field_simp
    rw [hBe, hGe]
    field_simp
    ring
  rw [hX] at hb
  have h4 : A ^ p ≤ (γ * β ^ (p - 1)) ^ p := Real.rpow_le_rpow hA hb hp0.le
  rw [Real.mul_rpow hγpos.le hβp1.le, ← hGγ, ← Real.rpow_mul hβpos.le, mul_comm (p - 1) p,
    Real.rpow_mul hβpos.le, ← hBβ] at h4
  exact h4

/-! ## The general-tester bound (6.1) -/

lemma b_nonempty {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (N : MatrixMap a b ℂ) (hN : IsCPTP N) : Nonempty b := by
  by_contra hb
  rw [not_nonempty_iff] at hb
  obtain ⟨a0⟩ := (inferInstance : Nonempty a)
  have h := hN.2 (Matrix.single a0 a0 1)
  rw [Matrix.trace_single_eq_same] at h
  have h0 : (N (Matrix.single a0 a0 1)).trace = 0 := by
    unfold Matrix.trace
    exact Finset.sum_of_isEmpty _
  rw [h0] at h
  exact zero_ne_one h

lemma gFactor_pos {a b : Type} [Fintype a] [Fintype b] [Nonempty a] [Nonempty b] (n : ℕ) :
    1 ≤ gFactor a b n := by
  unfold gFactor
  have ha : 1 ≤ Fintype.card a := Fintype.card_pos
  have hb : 1 ≤ Fintype.card b := Fintype.card_pos
  have hd : 1 ≤ Fintype.card a ^ 2 * Fintype.card b ^ 2 :=
    Nat.mul_le_mul (Nat.one_le_pow _ _ ha) (Nat.one_le_pow _ _ hb)
  exact Nat.choose_pos (by omega)

lemma delta_le {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty b]
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) (n : ℕ) (p Kr θ : ℝ) (hp : 1 < p)
    (hKr : 0 ≤ Kr) (hθ : 0 < θ)
    (hren : ∀ T ∈ parTesters a b n, accProb N n T.1 ^ p ≤ Kr * accProb M n T.1 ^ (p - 1)) :
    Delta n ((p - 1) / (p * θ)) N M ≤ 1 / p * Kr * θ ^ (p - 1) := by
  have hp0 : 0 < p := by linarith
  unfold Delta
  apply Real.sSup_le _ (by positivity)
  rintro x ⟨σ, T, hσ, htr, hT, hσT, rfl⟩
  have hσpsd : σ.PosSemidef := by
    obtain ⟨b0⟩ := (inferInstance : Nonempty b)
    have h1 : (σ ⊗ₖ (1 : Matrix (Fin n → b) (Fin n → b) ℂ)).PosSemidef := by
      have := hT.add hσT
      rwa [add_sub_cancel] at this
    have h2 := h1.submatrix (fun i : Fin n → a => (i, fun _ => b0))
    have heq : (σ ⊗ₖ (1 : Matrix (Fin n → b) (Fin n → b) ℂ)).submatrix
        (fun i : Fin n → a => (i, fun _ => b0)) (fun i : Fin n → a => (i, fun _ => b0)) = σ := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
    rw [heq] at h2
    exact h2
  have hpar : (T, σ ⊗ₖ (1 : Matrix (Fin n → b) (Fin n → b) ℂ) - T) ∈ parTesters a b n :=
    ⟨hT, hσT, σ, hσpsd, htr, add_sub_cancel T _⟩
  have hA := accProb_nonneg N hN n T hT
  have hB := accProb_nonneg M hM n T hT
  have hx : (T * (choiPow N n - ((p - 1) / (p * θ)) • choiPow M n)).trace.re =
      accProb N n T - (p - 1) / (p * θ) * accProb M n T := by
    unfold accProb
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, Complex.sub_re,
      Complex.real_smul, Complex.re_ofReal_mul]
  have hr := hren _ hpar
  exact hx.trans_le (scalar_young p Kr θ (accProb N n T) (accProb M n T) hp hKr hθ hA hB hr)

lemma part1 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M)
    (hsupp : SuppLE (choi N) (choi M)) (n : ℕ) (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p) :
    ∀ T ∈ genTesters a b n,
      ENNReal.ofReal (accProb N n T.1 ^ p) ≤
        (gFactor a b n : ENNReal) *
          EReal.exp (((p - 1 : ℝ) : EReal) * stabDiv p (tensorPow N n) (tensorPow M n)) *
            ENNReal.ofReal (accProb M n T.1 ^ (p - 1)) := by
  intro T hT
  haveI : Nonempty b := b_nonempty N hN
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hren0 := (renyi_score_bound N M hN hM hsupp n hn p hp).1
  have hw : ∀ l : ℝ, 0 < l →
      accProb N n T.1 ≤ l * accProb M n T.1 + (gFactor a b n : ℝ) * Delta n l N M :=
    fun l hl => weighted_score_bound N M hN hM n hn l hl T hT
  have hA0 : 0 ≤ accProb N n T.1 := accProb_nonneg N hN n T.1 hT.1
  have hB0 : 0 ≤ accProb M n T.1 := accProb_nonneg M hM n T.1 hT.1
  obtain ⟨c, hc, hdom⟩ := choi_dominate N M hN hM hsupp
  have hAB := accProb_le_dom N M n T.1 hT.1 c (hdom n)
  have hg1 := gFactor_pos (a := a) (b := b) n
  have hg0 : (0 : ℝ) ≤ (gFactor a b n : ℝ) := Nat.cast_nonneg _
  have hdelta : ∀ Kr : ℝ, 0 ≤ Kr →
      (∀ T' ∈ parTesters a b n, accProb N n T'.1 ^ p ≤ Kr * accProb M n T'.1 ^ (p - 1)) →
      ∀ θ : ℝ, 0 < θ → Delta n ((p - 1) / (p * θ)) N M ≤ 1 / p * Kr * θ ^ (p - 1) :=
    fun Kr hKr hren θ hθ => delta_le N M hN hM n p Kr θ hp hKr hθ hren
  generalize hK : EReal.exp (((p - 1 : ℝ) : EReal) * stabDiv p (tensorPow N n) (tensorPow M n)) = K
    at hren0
  generalize hA : accProb N n T.1 = A at hA0 hAB hw
  generalize hB : accProb M n T.1 = B at hB0 hAB hw
  rcases hB0.eq_or_lt with hBz | hBpos
  · rw [← hBz, mul_zero] at hAB
    have hAz : A = 0 := le_antisymm hAB hA0
    rw [hAz, Real.zero_rpow hp0.ne', ENNReal.ofReal_zero]
    exact bot_le
  · by_cases hKt : K = ⊤
    · rw [hKt]
      have hgne : (gFactor a b n : ENNReal) ≠ 0 := by exact_mod_cast (show gFactor a b n ≠ 0 by omega)
      have hBne : ENNReal.ofReal (B ^ (p - 1)) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact Real.rpow_pos_of_pos hBpos _
      rw [ENNReal.mul_top hgne, ENNReal.top_mul hBne]
      exact le_top
    · set Kr := K.toReal with hKrdef
      have hKeq : K = ENNReal.ofReal Kr := (ENNReal.ofReal_toReal hKt).symm
      have hKr : 0 ≤ Kr := ENNReal.toReal_nonneg
      have hren : ∀ T' ∈ parTesters a b n,
          accProb N n T'.1 ^ p ≤ Kr * accProb M n T'.1 ^ (p - 1) := by
        intro T' hT'
        have h := hren0 T' hT'
        rw [hKeq, ← ENNReal.ofReal_mul hKr] at h
        exact (ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg hKr (Real.rpow_nonneg (accProb_nonneg M hM n T'.1 hT'.1) _))).1 h
      have hmain : A ^ p ≤ ((gFactor a b n : ℝ) * Kr) * B ^ (p - 1) := by
        by_cases hKr0 : Kr = 0
        · have hAz : A = 0 := by
            by_contra hAne
            have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hAne)
            set θ := 2 * (p - 1) * B / (p * A) with hθ
            have hθpos : 0 < θ := by positivity
            have hl : (p - 1) / (p * θ) * B = A / 2 := by
              rw [hθ]; field_simp
            have h1 := hw ((p - 1) / (p * θ)) (by positivity)
            have h2 := hdelta Kr hKr hren θ hθpos
            rw [hKr0, mul_zero, zero_mul] at h2
            have h3 : (gFactor a b n : ℝ) * Delta n ((p - 1) / (p * θ)) N M ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hg0 h2
            rw [hl] at h1
            linarith
          rw [hAz, Real.zero_rpow hp0.ne', hKr0, mul_zero, zero_mul]
        · have hKrpos : 0 < Kr := lt_of_le_of_ne hKr (Ne.symm hKr0)
          apply scalar_opt p ((gFactor a b n : ℝ) * Kr) A B hp
            (mul_pos (by exact_mod_cast (show 0 < gFactor a b n by omega)) hKrpos) hA0 hBpos
          intro θ hθ
          have h1 := hw ((p - 1) / (p * θ)) (by positivity)
          have h2 := hdelta Kr hKr hren θ hθ
          have h3 : (gFactor a b n : ℝ) * Delta n ((p - 1) / (p * θ)) N M ≤
              (gFactor a b n : ℝ) * (1 / p * Kr * θ ^ (p - 1)) :=
            mul_le_mul_of_nonneg_left h2 hg0
          have h4 : (gFactor a b n : ℝ) * (1 / p * Kr * θ ^ (p - 1)) =
              1 / p * ((gFactor a b n : ℝ) * Kr) * θ ^ (p - 1) := by ring
          calc A ≤ (p - 1) / (p * θ) * B + (gFactor a b n : ℝ) * Delta n ((p - 1) / (p * θ)) N M := h1
            _ ≤ (p - 1) / (p * θ) * B + (gFactor a b n : ℝ) * (1 / p * Kr * θ ^ (p - 1)) :=
                add_le_add le_rfl h3
            _ = (p - 1) / (p * θ) * B + 1 / p * ((gFactor a b n : ℝ) * Kr) * θ ^ (p - 1) := by
                rw [h4]
      rw [hKeq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hg0,
        ← ENNReal.ofReal_mul (mul_nonneg hg0 hKr)]
      exact ENNReal.ofReal_le_ofReal hmain

lemma part2 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (N M : MatrixMap a b ℂ) (n : ℕ) (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p) :
    EReal.exp (((p - 1 : ℝ) : EReal) * stabDiv p (tensorPow N n) (tensorPow M n)) ≤
      EReal.exp ((((n : ℝ) * (p - 1) : ℝ) : EReal) * regDiv p N M) := by
  apply EReal.exp_monotone
  have h1 : (((1 : ℝ) / n : ℝ) : EReal) * stabDiv p (tensorPow N n) (tensorPow M n) ≤
      regDiv p N M := by
    unfold regDiv
    exact le_iSup₂_of_le (f := fun (k : ℕ) (_ : 1 ≤ k) =>
      (((1 : ℝ) / k : ℝ) : EReal) * stabDiv p (tensorPow N k) (tensorPow M k)) n hn le_rfl
  have hnp : (0 : EReal) ≤ (((n : ℝ) * (p - 1) : ℝ) : EReal) := by
    have : (0 : ℝ) ≤ (n : ℝ) * (p - 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    exact_mod_cast this
  have h2 := mul_le_mul_of_nonneg_left h1 hnp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (((n : ℝ) * (p - 1) : ℝ) : EReal) * ((((1 : ℝ) / n : ℝ) : EReal) *
      stabDiv p (tensorPow N n) (tensorPow M n)) =
      (((p - 1 : ℝ) : EReal)) * stabDiv p (tensorPow N n) (tensorPow M n) := by
    rw [← mul_assoc, ← EReal.coe_mul]
    congr 2
    field_simp
  rw [e] at h2
  exact h2

lemma gen_norm {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (N : MatrixMap a b ℂ) (hN : IsCPTP N) (n : ℕ) (T : Matrix (Idx a b n) (Idx a b n) ℂ ×
      Matrix (Idx a b n) (Idx a b n) ℂ) (hT : T ∈ genTesters a b n) :
    accProb N n T.1 + accProb N n T.2 = 1 := by
  have h := hT.2.2 (fun _ => N) (fun _ => hN)
  have h2 : ((T.1 + T.2) * choiPow N n).trace = 1 := h
  unfold accProb
  rw [Matrix.add_mul, Matrix.trace_add] at h2
  have := congrArg Complex.re h2
  rw [Complex.add_re, Complex.one_re] at this
  exact this

/-- The combination of (6.1) with the regularization bound, for a finite regularized
divergence `d`. -/
lemma combined {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M)
    (hsupp : SuppLE (choi N) (choi M)) (n : ℕ) (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p) (d : ℝ)
    (hd : regDiv p N M = (d : EReal)) (T : Matrix (Idx a b n) (Idx a b n) ℂ ×
      Matrix (Idx a b n) (Idx a b n) ℂ) (hT : T ∈ genTesters a b n) :
    accProb N n T.1 ^ p ≤ (gFactor a b n : ℝ) * Real.exp ((n : ℝ) * (p - 1) * d) *
      accProb M n T.1 ^ (p - 1) := by
  have h1 := part1 N M hN hM hsupp n hn p hp T hT
  have h2 := part2 N M n hn p hp
  rw [hd, ← EReal.coe_mul, EReal.exp_coe] at h2
  have h3 := h1.trans (mul_le_mul_left (mul_le_mul_right h2 _) _)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (Real.rpow_nonneg (accProb_nonneg M hM n T.1 hT.1) _))).1 h3

lemma combined_bot {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a]
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M)
    (hsupp : SuppLE (choi N) (choi M)) (n : ℕ) (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p)
    (hd : regDiv p N M = ⊥) (T : Matrix (Idx a b n) (Idx a b n) ℂ ×
      Matrix (Idx a b n) (Idx a b n) ℂ) (hT : T ∈ genTesters a b n) :
    accProb N n T.1 = 0 := by
  have h1 := part1 N M hN hM hsupp n hn p hp T hT
  have h2 := part2 N M n hn p hp
  have hnp : (0 : ℝ) < (n : ℝ) * (p - 1) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith
  rw [hd, EReal.coe_mul_bot_of_pos hnp, EReal.exp_bot] at h2
  have h3 := h1.trans (mul_le_mul_left (mul_le_mul_right h2 _) _)
  rw [mul_zero, zero_mul] at h3
  have h4 : ENNReal.ofReal (accProb N n T.1 ^ p) = 0 := le_antisymm h3 bot_le
  rw [ENNReal.ofReal_eq_zero] at h4
  have hA0 := accProb_nonneg N hN n T.1 hT.1
  rcases hA0.eq_or_lt with h | h
  · exact h.symm
  · exact absurd h4 (not_le.2 (Real.rpow_pos_of_pos h _))

end W3FUC

/-- Finite-use converse (6.1)-(6.3), arXiv:2609.30268v1, Section 6.1, p. 16. -/
theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M)
    (hsupp : SuppLE (choi N) (choi M)) (n : ℕ) (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p) :
    (∀ T ∈ genTesters a b n,
      ENNReal.ofReal (accProb N n T.1 ^ p) ≤
        (gFactor a b n : ENNReal) *
          EReal.exp (((p - 1 : ℝ) : EReal) * stabDiv p (tensorPow N n) (tensorPow M n)) *
            ENNReal.ofReal (accProb M n T.1 ^ (p - 1))) ∧
    EReal.exp (((p - 1 : ℝ) : EReal) * stabDiv p (tensorPow N n) (tensorPow M n)) ≤
      EReal.exp ((((n : ℝ) * (p - 1) : ℝ) : EReal) * regDiv p N M) ∧
    (∀ ε : ℝ, 0 ≤ ε → ε < 1 →
      DH .gen ε n N M ≤ ((n : ℝ) : EReal) * regDiv p N M +
        (((Real.log (gFactor a b n) + p * Real.log (1 / (1 - ε))) / (p - 1) : ℝ) : EReal)) ∧
    (∀ r : ℝ, ∀ T ∈ genTesters a b n, accProb M n T.1 ≤ Real.exp (-((n : ℝ) * r)) →
      ENNReal.ofReal (accProb N n T.1) ≤
        ENNReal.ofReal ((gFactor a b n : ℝ) ^ (1 / p)) *
          EReal.exp (-((((n : ℝ) * (p - 1) / p : ℝ) : EReal) * ((r : EReal) - regDiv p N M)))) := by
  haveI : Nonempty b := W3FUC.b_nonempty N hN
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hg1 := W3FUC.gFactor_pos (a := a) (b := b) n
  have hgpos : (0 : ℝ) < gFactor a b n := by exact_mod_cast (show 0 < gFactor a b n by omega)
  refine ⟨W3FUC.part1 N M hN hM hsupp n hn p hp, W3FUC.part2 N M n hn p hp, ?_, ?_⟩
  · intro ε hε0 hε1
    set C : ℝ := (Real.log (gFactor a b n) + p * Real.log (1 / (1 - ε))) / (p - 1) with hC
    generalize hD : regDiv p N M = D
    induction D using EReal.rec with
    | top =>
      rw [EReal.coe_mul_top_of_pos hnpos, EReal.top_add_coe]
      exact le_top
    | bot =>
      have hβ : beta .gen ε n N M = ⊤ := by
        unfold beta
        refine le_antisymm le_top (le_iInf₂ fun T hT => ?_)
        exfalso
        have hA := W3FUC.combined_bot N M hN hM hsupp n hn p hp hD T hT.1
        have hnorm := W3FUC.gen_norm N hN n T hT.1
        have h2 := hT.2
        generalize accProb N n T.1 = A at hA hnorm
        generalize accProb N n T.2 = A2 at hnorm h2
        linarith
      unfold DH
      rw [hβ, ENNReal.log_top]
      exact bot_le
    | coe d =>
      set R : ℝ := (n : ℝ) * d + C with hR
      have hβ : ENNReal.ofReal (Real.exp (-R)) ≤ beta .gen ε n N M := by
        unfold beta
        refine le_iInf₂ fun T hT => ?_
        have hcomb := W3FUC.combined N M hN hM hsupp n hn p hp d hD T hT.1
        have hnorm := W3FUC.gen_norm N hN n T hT.1
        have h2 := hT.2
        have hB0 := W3FUC.accProb_nonneg M hM n T.1 hT.1.1
        generalize accProb N n T.1 = A at hcomb hnorm
        generalize accProb N n T.2 = A2 at hnorm h2
        generalize accProb M n T.1 = B at hcomb hB0 ⊢
        have hA : 1 - ε ≤ A := by linarith
        have h1ε : 0 < 1 - ε := by linarith
        have hAp : (1 - ε) ^ p ≤ A ^ p := Real.rpow_le_rpow h1ε.le hA hp0.le
        have hE : 0 < Real.exp ((n : ℝ) * (p - 1) * d) := Real.exp_pos _
        have hBp : (1 - ε) ^ p ≤ (gFactor a b n : ℝ) * Real.exp ((n : ℝ) * (p - 1) * d) *
            B ^ (p - 1) := hAp.trans hcomb
        have hpos1 : 0 < (1 - ε) ^ p := Real.rpow_pos_of_pos h1ε _
        have hBpos : 0 < B := by
          rcases hB0.eq_or_lt with h | h
          · rw [← h, Real.zero_rpow hp1.ne', mul_zero] at hBp
            linarith
          · exact h
        have hlog := Real.log_le_log hpos1 hBp
        rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hBpos _).ne',
          Real.log_mul hgpos.ne' hE.ne', Real.log_exp, Real.log_rpow h1ε,
          Real.log_rpow hBpos] at hlog
        have hlogB : -R ≤ Real.log B := by
          rw [hR, hC]
          have e : Real.log (1 / (1 - ε)) = -Real.log (1 - ε) := by
            rw [one_div, Real.log_inv]
          rw [e]
          rw [show -((n : ℝ) * d + (Real.log (gFactor a b n) + p * -Real.log (1 - ε)) / (p - 1)) =
            ((p * Real.log (1 - ε) - Real.log (gFactor a b n)) / (p - 1)) - n * d by
              field_simp; ring]
          rw [sub_le_iff_le_add, div_le_iff₀ hp1]
          nlinarith
        have : Real.exp (-R) ≤ B := by
          calc Real.exp (-R) ≤ Real.exp (Real.log B) := Real.exp_le_exp.2 hlogB
            _ = B := Real.exp_log hBpos
        exact ENNReal.ofReal_le_ofReal this
      have hlog := ENNReal.log_monotone hβ
      rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
      unfold DH
      have h3 := EReal.neg_le_neg_iff.2 hlog
      rw [← EReal.coe_neg, neg_neg] at h3
      calc -ENNReal.log (beta .gen ε n N M) ≤ (R : EReal) := h3
        _ = ((n : ℝ) : EReal) * (d : EReal) + (C : EReal) := by
          rw [hR, EReal.coe_add, EReal.coe_mul]
  · intro r T hT hB
    generalize hD : regDiv p N M = D
    have hc : (0 : ℝ) < (n : ℝ) * (p - 1) / p := by positivity
    induction D using EReal.rec with
    | top =>
      rw [EReal.sub_top, EReal.coe_mul_bot_of_pos hc, EReal.neg_bot, EReal.exp_top]
      have hne : ENNReal.ofReal ((gFactor a b n : ℝ) ^ (1 / p)) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact Real.rpow_pos_of_pos hgpos _
      rw [ENNReal.mul_top hne]
      exact le_top
    | bot =>
      rw [W3FUC.combined_bot N M hN hM hsupp n hn p hp hD T hT, ENNReal.ofReal_zero]
      exact bot_le
    | coe d =>
      have hcomb := W3FUC.combined N M hN hM hsupp n hn p hp d hD T hT
      have hA0 := W3FUC.accProb_nonneg N hN n T.1 hT.1
      have hB0 := W3FUC.accProb_nonneg M hM n T.1 hT.1
      rw [← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_neg, EReal.exp_coe,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      apply ENNReal.ofReal_le_ofReal
      generalize accProb N n T.1 = A at hcomb hA0 ⊢
      generalize accProb M n T.1 = B at hcomb hB0 hB
      have hBp : B ^ (p - 1) ≤ Real.exp (-((n : ℝ) * r)) ^ (p - 1) :=
        Real.rpow_le_rpow hB0 hB hp1.le
      rw [← Real.exp_mul] at hBp
      have hE : 0 ≤ (gFactor a b n : ℝ) * Real.exp ((n : ℝ) * (p - 1) * d) := by positivity
      have h1 : A ^ p ≤ (gFactor a b n : ℝ) * Real.exp ((n : ℝ) * (p - 1) * d) *
          Real.exp (-((n : ℝ) * r) * (p - 1)) :=
        hcomb.trans (mul_le_mul_of_nonneg_left hBp hE)
      rw [mul_assoc, ← Real.exp_add] at h1
      have h2 : A ≤ ((gFactor a b n : ℝ) *
          Real.exp ((n : ℝ) * (p - 1) * d + -((n : ℝ) * r) * (p - 1))) ^ p⁻¹ := by
        have := Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) h1 (inv_nonneg.2 hp0.le)
        rwa [Real.rpow_rpow_inv hA0 hp0.ne'] at this
      rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul] at h2
      calc A ≤ (gFactor a b n : ℝ) ^ p⁻¹ *
            Real.exp (((n : ℝ) * (p - 1) * d + -((n : ℝ) * r) * (p - 1)) * p⁻¹) := h2
        _ = (gFactor a b n : ℝ) ^ (1 / p) *
            Real.exp (-((n : ℝ) * (p - 1) / p * (r - d))) := by
          rw [one_div]
          congr 2
          field_simp
          ring
