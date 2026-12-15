-- Prove2me | solution 1 for P103.cited_h_DT33
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:33:16.363841+00:00
-- url     : https://prove2.me/submissions/7b279958-520a-4c30-ab78-1fa0f6b60dcd

import Mathlib
import Definitions.hex_5b.hex_f3.Def_P1_03_homPoly
import Definitions.hex_1e.hex_bd.Def_P1_03_IsRegularHom
import Definitions.hex_f1.hex_cf.Def_P1_03_IsEigenvalue
import Definitions.hex_59.hex_9e.Def_P1_03_IsRightEigenvector
import Definitions.hex_82.hex_44.Def_P1_03_IsLeftEigenvector
import Definitions.hex_a3.hex_ea.Def_P1_03_IsSimpleEigenvalue
import Definitions.hex_0f.hex_46.Def_P1_03_DAlpha
import Definitions.hex_e8.hex_e9.Def_P1_03_DBeta

open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
open P103

variable {n k : ℕ}


lemma homPoly_apply (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) (a b : ℂ) (r c : Fin n) :
    homPoly B a b r c = ∑ i : Fin (k+1), (a ^ (i : ℕ) * b ^ (k - (i : ℕ))) * B i r c := by
  simp [homPoly, Matrix.sum_apply]

lemma DAlpha_apply (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) (a b : ℂ) (r c : Fin n) :
    DAlpha B a b r c = ∑ i : Fin (k+1), (((i : ℕ) : ℂ) * a ^ ((i : ℕ) - 1) * b ^ (k - (i : ℕ))) * B i r c := by
  simp only [DAlpha, Matrix.of_apply, homPoly_apply]
  rw [deriv_fun_sum (fun i _ => by fun_prop)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [deriv_fun_mul, mul_assoc]

lemma DBeta_apply (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) (a b : ℂ) (r c : Fin n) :
    DBeta B a b r c = ∑ i : Fin (k+1), (a ^ (i : ℕ) * (((k - (i : ℕ) : ℕ) : ℂ) * b ^ (k - (i : ℕ) - 1))) * B i r c := by
  simp only [DBeta, Matrix.of_apply, homPoly_apply]
  rw [deriv_fun_sum (fun i _ => by fun_prop)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [deriv_fun_mul, mul_assoc]

lemma poly_entry0 (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) (a b : ℂ) (r c : Fin n) :
    (∑ i : Fin (k + 1),
      (C a + X * C (-(conj b))) ^ (i : ℕ) * (C b + X * C (conj a)) ^ (k - (i : ℕ)) *
        C (B i r c)).eval 0 = homPoly B a b r c := by
  simp [homPoly_apply, eval_finsetSum]

lemma poly_entry1 (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) (a b : ℂ) (r c : Fin n) :
    (derivative (∑ i : Fin (k + 1),
      (C a + X * C (-(conj b))) ^ (i : ℕ) * (C b + X * C (conj a)) ^ (k - (i : ℕ)) *
        C (B i r c))).eval 0 = conj a * DBeta B a b r c - conj b * DAlpha B a b r c := by
  simp only [DAlpha_apply, DBeta_apply, derivative_sum, eval_finsetSum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [derivative_mul, derivative_pow, mul_assoc]
  ring
lemma rm_one_iff (p : ℂ[X]) :
    p.rootMultiplicity 0 = 1 ↔ p.eval 0 = 0 ∧ (derivative p).eval 0 ≠ 0 := by
  by_cases hp : p = 0
  · subst hp; simp
  · have h1 := one_lt_rootMultiplicity_iff_isRoot (t := (0:ℂ)) hp
    have h2 := rootMultiplicity_pos (x := (0:ℂ)) hp
    simp only [IsRoot.def] at h1 h2
    constructor
    · intro h
      have hpos : 0 < p.rootMultiplicity 0 := by omega
      have hnl : ¬ 1 < p.rootMultiplicity 0 := by omega
      exact ⟨h2.1 hpos, fun h' => hnl (h1.2 ⟨h2.1 hpos, h'⟩)⟩
    · rintro ⟨ha, hb⟩
      have hpos : 0 < p.rootMultiplicity 0 := h2.2 ha
      have hnl : ¬ 1 < p.rootMultiplicity 0 := fun h => hb (h1.1 h).2
      omega







lemma jac {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ[X]) :
    (derivative Q.det).eval 0 = ∑ i : Fin n,
      ((Q.map (eval 0)).updateCol i (fun j => (derivative (Q j i)).eval 0)).det := by
  classical
  simp_rw [det_apply', derivative_sum, eval_finsetSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [derivative_intCast_mul, derivative_prod_finset, eval_mul, eval_intCast, eval_finsetSum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp [eval_prod]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have : j ≠ i := Finset.ne_of_mem_erase hj
  simp [Matrix.updateCol_ne this]

lemma rank_add_le' {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  calc Module.finrank ℂ (LinearMap.range (A.mulVecLin + B.mulVecLin))
      ≤ Module.finrank ℂ ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
        Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

lemma adj_zero_of_rank {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (h : A.rank + 1 < n) :
    A.adjugate = 0 := by
  ext i j
  rw [adjugate_apply]
  by_contra hne
  have hne' : (A.updateRow j (Pi.single i 1)).det ≠ 0 := hne
  have h1 := Matrix.rank_of_det_ne_zero hne'
  have h2 : A.updateRow j (Pi.single i 1) =
      A + Matrix.vecMulVec (Pi.single j 1) (Pi.single i 1 - A j) := by
    ext r c
    by_cases hr : r = j
    · subst hr; simp [Matrix.vecMulVec_apply]
    · simp [Matrix.vecMulVec_apply, hr, Matrix.updateRow_ne hr]
  rw [h2] at h1
  have h3 := rank_add_le' A (Matrix.vecMulVec (Pi.single j 1) (Pi.single i 1 - A j))
  have h4 := Matrix.rank_vecMulVec_le (Pi.single j (1:ℂ) : Fin n → ℂ) (Pi.single i 1 - A j)
  simp only [Fintype.card_fin] at h1
  omega


lemma ker_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hr : A.rank + 1 = n) (x : Fin n → ℂ)
    (hx : x ≠ 0) (hAx : A *ᵥ x = 0) : ∀ z, A *ᵥ z = 0 → ∃ c : ℂ, z = c • x := by
  intro z hz
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  simp only [Module.finrank_fin_fun] at h
  have h1 : Module.finrank ℂ (LinearMap.ker A.mulVecLin) = 1 := by
    unfold Matrix.rank at hr; omega
  have hxk : x ∈ LinearMap.ker A.mulVecLin := by simpa using hAx
  have hzk : z ∈ LinearMap.ker A.mulVecLin := by simpa using hz
  have hv : (⟨x, hxk⟩ : LinearMap.ker A.mulVecLin) ≠ 0 := by
    intro h; apply hx; simpa using congrArg Subtype.val h
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hv).1 h1 ⟨z, hzk⟩
  exact ⟨c, by simpa using (congrArg Subtype.val hc).symm⟩

lemma adj_struct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hdet : A.det = 0) (hr : A.rank + 1 = n)
    (x y : Fin n → ℂ) (hx : x ≠ 0) (hAx : A *ᵥ x = 0) (hy : y ≠ 0) (hyA : star y ᵥ* A = 0) :
    ∃ c : ℂ, A.adjugate = c • Matrix.vecMulVec x (star y) := by
  have hker := ker_one A hr x hx hAx
  have hkerT := ker_one Aᵀ (by rw [Matrix.rank_transpose]; exact hr) (star y)
    (by intro h; apply hy; simpa using congrArg star h) (by rw [Matrix.mulVec_transpose]; exact hyA)
  have hAadj : A * A.adjugate = 0 := by rw [mul_adjugate, hdet]; simp
  have hadjA : A.adjugate * A = 0 := by rw [adjugate_mul, hdet]; simp
  -- columns of adj in ker A
  have hcol : ∀ j, ∃ s : ℂ, (fun i => A.adjugate i j) = s • x := by
    intro j
    apply hker
    ext i
    have := congrFun (congrFun hAadj i) j
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
  have hrow : ∀ i, ∃ d : ℂ, (fun j => A.adjugate i j) = d • star y := by
    intro i
    apply hkerT
    ext k
    have := congrFun (congrFun hadjA i) k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    simpa [Matrix.mul_apply, mul_comm] using this
  obtain ⟨i0, hi0⟩ : ∃ i0, x i0 ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  obtain ⟨d0, hd0⟩ := hrow i0
  refine ⟨d0 / x i0, ?_⟩
  ext i j
  obtain ⟨s, hs⟩ := hcol j
  have e1 : A.adjugate i0 j = s * x i0 := by simpa using congrFun hs i0
  have e2 : A.adjugate i0 j = d0 * star y j := by simpa using congrFun hd0 j
  have e3 : A.adjugate i j = s * x i := by simpa using congrFun hs i
  have : s = d0 * star y j / x i0 := by rw [eq_div_iff hi0]; exact e1.symm.trans e2
  simp [Matrix.vecMulVec_apply, e3, this]
  field_simp

lemma sum_updateCol_eq_trace {n : ℕ} (A N : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i : Fin n, (A.updateCol i (fun j => N j i)).det = Matrix.trace (A.adjugate * N) := by
  simp_rw [← cramer_apply, cramer_eq_adjugate_mulVec]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.mulVec, dotProduct]

open scoped ComplexOrder in
lemma adj_ne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hdet : A.det = 0) (hr : A.rank + 1 = n)
    (x y : Fin n → ℂ) (hx : x ≠ 0) (hAx : A *ᵥ x = 0) (hy : y ≠ 0) (hyA : star y ᵥ* A = 0) :
    A.adjugate ≠ 0 := by
  classical
  have hker := ker_one A hr x hx hAx
  set R : Matrix (Fin n) (Fin n) ℂ := Matrix.vecMulVec y (star x) with hR
  set G := A + R with hG
  have hGdet : G.det ≠ 0 := by
    intro h0
    obtain ⟨z, hz0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have e1 : G *ᵥ z = A *ᵥ z + (star x ⬝ᵥ z) • y := by
      simp [hG, hR, Matrix.add_mulVec, Matrix.vecMulVec_mulVec]
    have e2 : star y ⬝ᵥ (A *ᵥ z) = 0 := by
      rw [Matrix.dotProduct_mulVec, hyA]; simp
    have e3 : (star x ⬝ᵥ z) * (star y ⬝ᵥ y) = 0 := by
      have := congrArg (fun w => star y ⬝ᵥ w) (e1.symm.trans hz)
      simp only [dotProduct_add, dotProduct_smul, e2, dotProduct_zero, zero_add, smul_eq_mul] at this
      exact this
    have hyy : star y ⬝ᵥ y ≠ 0 := by
      intro h; exact hy (dotProduct_star_self_eq_zero.1 h)
    have e4 : star x ⬝ᵥ z = 0 := by
      rcases mul_eq_zero.1 e3 with h | h
      · exact h
      · exact absurd h hyy
    have e5 : A *ᵥ z = 0 := by
      have := hz; rw [e1, e4] at this; simpa using this
    obtain ⟨c, hc⟩ := hker z e5
    have hxx : star x ⬝ᵥ x ≠ 0 := by
      intro h; exact hx (dotProduct_star_self_eq_zero.1 h)
    rw [hc] at e4 hz0
    simp only [dotProduct_smul, smul_eq_mul] at e4
    rcases mul_eq_zero.1 e4 with h | h
    · apply hz0; simp [h]
    · exact hxx h
  -- the polynomial p(t) = det (A + t R)
  let Q : Matrix (Fin n) (Fin n) ℂ[X] := A.map C + (X : ℂ[X]) • R.map C
  have hQ : ∀ t : ℂ, (Q.map (eval t)) = A + t • R := by
    intro t; ext i j
    simp only [Q, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, eval_add, eval_C,
      eval_mul, eval_X, smul_eq_mul]
  have hκ : ∀ t : ℂ, (A + t • R).det = G.det * (1 + (t - 1) * (star x ⬝ᵥ (G⁻¹ *ᵥ y))) := by
    intro t
    have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hGdet
    have : A + t • R = G * (1 + Matrix.replicateCol Unit ((t - 1) • (G⁻¹ *ᵥ y)) *
        Matrix.replicateRow Unit (star x)) := by
      rw [Matrix.mul_add, Matrix.mul_one]
      have : G * (Matrix.replicateCol Unit ((t - 1) • (G⁻¹ *ᵥ y)) * Matrix.replicateRow Unit (star x))
          = (t - 1) • R := by
        have hu : G *ᵥ ((t - 1) • (G⁻¹ *ᵥ y)) = (t - 1) • y := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGu,
            Matrix.one_mulVec]
        rw [← Matrix.mul_assoc, ← Matrix.replicateCol_mulVec, hu, hR, Matrix.vecMulVec_eq Unit,
          Matrix.replicateCol_smul, Matrix.smul_mul]
      rw [this]; ext i j; simp [hG, sub_smul]
    rw [this, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct_smul]
  have hκ1 : star x ⬝ᵥ (G⁻¹ *ᵥ y) = 1 := by
    have h0 := hκ 0
    simp only [zero_smul, add_zero, hdet] at h0
    have : (1 + (0 - 1) * (star x ⬝ᵥ (G⁻¹ *ᵥ y))) = 0 := by
      rcases mul_eq_zero.1 h0.symm with h | h
      · exact absurd h hGdet
      · exact h
    linear_combination -this
  have hp : Q.det = C G.det * X := by
    apply Polynomial.funext
    intro t
    have := RingHom.map_det (Polynomial.evalRingHom t) Q
    simp only [Polynomial.coe_evalRingHom] at this
    rw [eval_mul, eval_C, eval_X, this]
    have h2 : (Polynomial.evalRingHom t).mapMatrix Q = Q.map (eval t) := rfl
    rw [h2, hQ, hκ, hκ1]; ring
  have hj := jac Q
  rw [hp, derivative_mul, derivative_X, derivative_C] at hj
  simp only [zero_mul, one_mul, zero_add, eval_C] at hj
  have h0 : Q.map (eval 0) = A := by rw [hQ]; simp
  have h1 : ∀ i j, (derivative (Q j i)).eval 0 = R j i := by
    intro i j
    simp [Q]
  simp only [h0, h1] at hj
  rw [sum_updateCol_eq_trace] at hj
  intro hadj
  rw [hadj] at hj
  simp at hj
  exact hGdet hj


lemma rank_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) (hx : x ≠ 0)
    (hAx : A *ᵥ x = 0) : A.rank + 1 ≤ n := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  simp only [Module.finrank_fin_fun] at h
  have hxk : x ∈ LinearMap.ker A.mulVecLin := by simpa using hAx
  have : 0 < Module.finrank ℂ (LinearMap.ker A.mulVecLin) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨x, hxk⟩, ?_⟩
    intro h; apply hx; simpa using congrArg Subtype.val h
  unfold Matrix.rank; omega

lemma trace_rank_one {n : ℕ} (c : ℂ) (x w : Fin n → ℂ) (N : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace ((c • Matrix.vecMulVec x w) * N) = c * (w ⬝ᵥ (N *ᵥ x)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma K {n : ℕ} (A N : Matrix (Fin n) (Fin n) ℂ) (hdet : A.det = 0)
    (x y : Fin n → ℂ) (hx : x ≠ 0) (hAx : A *ᵥ x = 0) (hy : y ≠ 0) (hyA : star y ᵥ* A = 0) :
    (A.rank + 1 = n ∧ star y ⬝ᵥ (N *ᵥ x) ≠ 0) ↔ Matrix.trace (A.adjugate * N) ≠ 0 := by
  constructor
  · rintro ⟨hr, hne⟩
    obtain ⟨c, hc⟩ := adj_struct A hdet hr x y hx hAx hy hyA
    have hc0 : c ≠ 0 := by
      intro h; apply adj_ne A hdet hr x y hx hAx hy hyA; rw [hc, h]; simp
    rw [hc, trace_rank_one]
    exact mul_ne_zero hc0 hne
  · intro ht
    have hle := rank_lt A x hx hAx
    have hadj : A.adjugate ≠ 0 := by
      intro h; apply ht; rw [h]; simp
    have hr : A.rank + 1 = n := by
      by_contra hcon
      exact hadj (adj_zero_of_rank A (by omega))
    refine ⟨hr, ?_⟩
    obtain ⟨c, hc⟩ := adj_struct A hdet hr x y hx hAx hy hyA
    rw [hc, trace_rank_one] at ht
    intro h; apply ht; rw [h]; simp


theorem solution :
    ∀ (n' m' : ℕ) (A : Fin (m' + 1) → Matrix (Fin n') (Fin n') ℂ) (a b : ℂ)
      (x' y' : Fin n' → ℂ),
      IsRegularHom A → IsEigenvalue A a b →
      IsLeftEigenvector A a b y' → IsRightEigenvector A a b x' →
      ((Matrix.rank (homPoly A a b) = n' - 1 ∧
          star y' ⬝ᵥ ((conj b • DAlpha A a b - conj a • DBeta A a b) *ᵥ x') ≠ 0) ↔
        IsSimpleEigenvalue A a b) := by
  intro n' m' A a b x' y' _ hev hl hr
  obtain ⟨hab, hdet⟩ := hev
  obtain ⟨hx0, hxA⟩ := hr
  obtain ⟨hy0, hyA⟩ := hl
  set M : Matrix (Fin n') (Fin n') ℂ := conj a • DBeta A a b - conj b • DAlpha A a b with hM
  let Q : Matrix (Fin n') (Fin n') ℂ[X] := Matrix.of fun r c => ∑ i : Fin (m' + 1),
      (C a + X * C (-(conj b))) ^ (i : ℕ) * (C b + X * C (conj a)) ^ (m' - (i : ℕ)) *
        C (A i r c)
  have hdl : detAlongLine A a b = Q.det := rfl
  have hQ0 : Q.map (eval 0) = homPoly A a b := by
    ext r c; exact poly_entry0 A a b r c
  have hQ1 : ∀ i j, (derivative (Q j i)).eval 0 = M j i := by
    intro i j
    simp only [hM, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact poly_entry1 A a b j i
  have hp0 : Q.det.eval 0 = 0 := by
    have := RingHom.map_det (Polynomial.evalRingHom 0) Q
    simp only [Polynomial.coe_evalRingHom] at this
    have h2 : (Polynomial.evalRingHom 0).mapMatrix Q = Q.map (eval 0) := rfl
    rw [h2, hQ0] at this
    simpa [hdet] using this
  have hj := jac Q
  simp only [hQ0, hQ1] at hj
  rw [sum_updateCol_eq_trace] at hj
  have hsimple : IsSimpleEigenvalue A a b ↔ Matrix.trace ((homPoly A a b).adjugate * M) ≠ 0 := by
    unfold IsSimpleEigenvalue
    rw [hdl, rm_one_iff, hj]
    simp [hab, hp0]
  rw [hsimple, ← K (homPoly A a b) M hdet x' y' hx0 hxA hy0 hyA]
  have hle := rank_lt (homPoly A a b) x' hx0 hxA
  have hneg : (conj b • DAlpha A a b - conj a • DBeta A a b) = -M := by
    rw [hM]; abel
  rw [hneg, Matrix.neg_mulVec, dotProduct_neg, neg_ne_zero]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
