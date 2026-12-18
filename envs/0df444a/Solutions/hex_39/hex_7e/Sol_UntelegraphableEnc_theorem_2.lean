-- Prove2me | solution 1 for UntelegraphableEnc.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:34:45.012922+00:00
-- url     : https://prove2.me/submissions/8529a202-d4fd-4ae0-9b3b-9a3fe7bd6b3d

import Mathlib
import Definitions.hex_11.hex_1a.Def_UntelegraphableEnc_HaarScheme

open Matrix MeasureTheory
open scoped ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

namespace W81

noncomputable section

open QAdvFew.PoQOracle.Supplement

instance haarU_isHaar (ι : Type) [Fintype ι] [DecidableEq ι] : (haarU ι).IsHaarMeasure := by
  unfold haarU; infer_instance

instance haarU_rightInv (ι : Type) [Fintype ι] [DecidableEq ι] :
    (haarU ι).IsMulRightInvariant := by
  constructor
  intro g
  have : IsProbabilityMeasure (Measure.map (· * g) (haarU ι)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace (Measure.map (· * g) (haarU ι)) (haarU ι)
  have h1 : (Measure.map (· * g) (haarU ι)) Set.univ = 1 := measure_univ
  rw [h] at h1
  have hc : (Measure.map (· * g) (haarU ι)).haarScalarFactor (haarU ι) = 1 := by
    rw [Measure.smul_apply, measure_univ] at h1
    simpa using h1
  rw [h, hc, one_smul]

variable {D : ℕ}

lemma integrable_of_cont {f : Matrix.unitaryGroup (Fin D) ℂ → ℝ} (hf : Continuous f) :
    Integrable f (haarU (Fin D)) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- entry of a unitary -/
def ent (k j : Fin D) (U : Matrix.unitaryGroup (Fin D) ℂ) : ℂ := (U : Matrix (Fin D) (Fin D) ℂ) k j

@[fun_prop] lemma cont_ent (k j : Fin D) : Continuous (ent k j) := continuous_subtype_val.matrix_elem k j

/-- permutation unitary -/
def permU (τ : Equiv.Perm (Fin D)) : Matrix.unitaryGroup (Fin D) ℂ :=
  ⟨(1 : Matrix (Fin D) (Fin D) ℂ).submatrix id τ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.conjTranspose_one]
    have := Matrix.submatrix_mul_equiv (1 : Matrix (Fin D) (Fin D) ℂ) (1 : Matrix (Fin D) (Fin D) ℂ) id τ id
    simp only [Matrix.mul_one, Matrix.submatrix_id_id] at this
    exact this⟩

lemma ent_mul_permU (τ : Equiv.Perm (Fin D)) (k j : Fin D) (U : Matrix.unitaryGroup (Fin D) ℂ) :
    ent k j (U * permU τ) = ent k (τ j) U := by
  show ((U : Matrix (Fin D) (Fin D) ℂ) * (1 : Matrix (Fin D) (Fin D) ℂ).submatrix id τ) k j = _
  simp [Matrix.mul_apply, Matrix.one_apply, ent]

/-- phase unitary on one column -/
def phU (j0 : Fin D) (c : ℂ) (hc : c * star c = 1) : Matrix.unitaryGroup (Fin D) ℂ :=
  ⟨Matrix.diagonal (fun j => if j = j0 then c else 1), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext j
    by_cases h : j = j0
    · simp only [h, Pi.star_apply, if_true, Pi.mul_apply, Pi.one_apply]; exact hc
    · simp [h]⟩

lemma ent_mul_phU (j0 : Fin D) (c : ℂ) (hc : c * star c = 1) (k j : Fin D)
    (U : Matrix.unitaryGroup (Fin D) ℂ) :
    ent k j (U * phU j0 c hc) = ent k j U * (if j = j0 then c else 1) := by
  show ((U : Matrix (Fin D) (Fin D) ℂ) * Matrix.diagonal (fun j => if j = j0 then c else 1)) k j = _
  simp [Matrix.mul_diagonal, ent]


/-- a rational rotation in the plane of columns `j0, j1` -/
def rotM (j0 j1 : Fin D) : Matrix (Fin D) (Fin D) ℂ := fun i j =>
  if j = j0 then (if i = j0 then 3/5 else if i = j1 then 4/5 else 0)
  else if j = j1 then (if i = j0 then -4/5 else if i = j1 then 3/5 else 0)
  else (if i = j then 1 else 0)

lemma rotM_unitary (j0 j1 : Fin D) (h : j0 ≠ j1) : star (rotM j0 j1) * rotM j0 j1 = 1 := by
  have h' : j1 ≠ j0 := fun e => h e.symm
  ext j l
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply]
  by_cases hj0 : j = j0
  · subst hj0
    rw [Fintype.sum_eq_add j j1 h]
    · by_cases hl0 : l = j
      · subst hl0; simp [rotM, h, h']; norm_num
      · by_cases hl1 : l = j1
        · subst hl1; simp [rotM, h, h']; norm_num
        · simp [rotM, h, h', hl0, hl1, Ne.symm hl0, Ne.symm hl1]
    · intro i hi; simp [rotM, hi.1, hi.2]
  · by_cases hj1 : j = j1
    · subst hj1
      rw [Fintype.sum_eq_add j0 j h]
      · by_cases hl0 : l = j0
        · subst hl0; simp [rotM, h, h']; norm_num
        · by_cases hl1 : l = j
          · subst hl1; simp [rotM, h, h']; norm_num
          · simp [rotM, h, h', hl0, hl1, Ne.symm hl0, Ne.symm hl1]
      · intro i hi; simp [rotM, hi.1, hi.2, h']
    · rw [Fintype.sum_eq_single j]
      · by_cases hl0 : l = j0
        · subst hl0; simp [rotM, hj0, hj1]
        · by_cases hl1 : l = j1
          · subst hl1; simp [rotM, hj0, hj1, h']
          · by_cases hjl : j = l
            · subst hjl; simp [rotM, hj0, hj1]
            · simp [rotM, hj0, hj1, hl0, hl1, hjl]
      · intro i hi; simp [rotM, hj0, hj1, hi]

def rotU (j0 j1 : Fin D) (h : j0 ≠ j1) : Matrix.unitaryGroup (Fin D) ℂ :=
  ⟨rotM j0 j1, Matrix.mem_unitaryGroup_iff'.mpr (rotM_unitary j0 j1 h)⟩

lemma ent_mul_rotU (j0 j1 : Fin D) (h : j0 ≠ j1) (k : Fin D) (U : Matrix.unitaryGroup (Fin D) ℂ) :
    ent k j0 (U * rotU j0 j1 h) = ent k j0 U * (3/5) + ent k j1 U * (4/5) := by
  show ((U : Matrix (Fin D) (Fin D) ℂ) * rotM j0 j1) k j0 = _
  rw [Matrix.mul_apply, Fintype.sum_eq_add j0 j1 h]
  · simp [rotM, h, Ne.symm h, ent]
  · intro i hi; simp [rotM, hi.1, hi.2]


/-! ## Row moments -/

def wt (k j : Fin D) (U : Matrix.unitaryGroup (Fin D) ℂ) : ℝ := Complex.normSq (ent k j U)

@[fun_prop] lemma cont_wt (k j : Fin D) : Continuous (wt k j) := Complex.continuous_normSq.comp (cont_ent k j)

lemma sum_wt (k : Fin D) (U : Matrix.unitaryGroup (Fin D) ℂ) : ∑ j, wt k j U = 1 := by
  have h := U.2
  rw [Matrix.mem_unitaryGroup_iff] at h
  have h2 := congrFun (congrFun h k) k
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.star_apply] at h2
  have h3 : (∑ j, (wt k j U : ℂ)) = 1 := by
    rw [← h2]; refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [wt, ent]
    rw [Complex.normSq_eq_conj_mul_self, mul_comm]; rfl
  exact_mod_cast h3

lemma int_perm (k : Fin D) (τ : Equiv.Perm (Fin D)) (F : (Fin D → ℝ) → ℝ) :
    ∫ U, F (fun j => wt k (τ j) U) ∂(haarU (Fin D)) = ∫ U, F (fun j => wt k j U) ∂(haarU (Fin D)) := by
  have := integral_mul_right_eq_self (μ := haarU (Fin D)) (fun U => F (fun j => wt k j U)) (permU τ)
  simpa only [wt, ent_mul_permU] using this

lemma intA_eq (k j0 j : Fin D) :
    ∫ U, wt k j U ^ 2 ∂(haarU (Fin D)) = ∫ U, wt k j0 U ^ 2 ∂(haarU (Fin D)) := by
  have := int_perm k (Equiv.swap j0 j) (fun w => w j0 ^ 2)
  simpa only [Equiv.swap_apply_left] using this

lemma intB_perm (k : Fin D) (τ : Equiv.Perm (Fin D)) (a b : Fin D) :
    ∫ U, wt k (τ a) U * wt k (τ b) U ∂(haarU (Fin D)) =
      ∫ U, wt k a U * wt k b U ∂(haarU (Fin D)) :=
  int_perm k τ (fun w => w a * w b)

lemma intB_eq (k j0 j1 : Fin D) (h01 : j0 ≠ j1) (j l : Fin D) (hjl : j ≠ l) :
    ∫ U, wt k j U * wt k l U ∂(haarU (Fin D)) = ∫ U, wt k j0 U * wt k j1 U ∂(haarU (Fin D)) := by
  set l' := Equiv.swap j0 j l with hl'
  have hl'0 : l' ≠ j0 := by
    intro e
    have : l = j := by
      have := congrArg (Equiv.swap j0 j) e
      simpa [hl'] using this
    exact hjl this.symm
  have e1 := intB_perm k (Equiv.swap j0 j) j0 l'
  have e1' : Equiv.swap j0 j l' = l := by simp [hl']
  rw [Equiv.swap_apply_left, e1'] at e1
  rw [e1]
  have e2 := intB_perm k (Equiv.swap j1 l') j0 j1
  rw [Equiv.swap_apply_of_ne_of_ne h01 (Ne.symm hl'0), Equiv.swap_apply_left] at e2
  exact e2


lemma intA_eq_two_intB (k j0 j1 : Fin D) (h01 : j0 ≠ j1) :
    ∫ U, wt k j0 U ^ 2 ∂(haarU (Fin D)) = 2 * ∫ U, wt k j0 U * wt k j1 U ∂(haarU (Fin D)) := by
  set A := ∫ U, wt k j0 U ^ 2 ∂(haarU (Fin D)) with hA
  set B := ∫ U, wt k j0 U * wt k j1 U ∂(haarU (Fin D)) with hB
  have hA1 : ∫ U, wt k j1 U ^ 2 ∂(haarU (Fin D)) = A := intA_eq k j0 j1
  have h10 : j1 ≠ j0 := fun e => h01 e.symm
  let g1 : Matrix.unitaryGroup (Fin D) ℂ → ℝ := fun U =>
    (9 * ((ent k j0 U).re ^ 2 + (ent k j0 U).im ^ 2) + 16 * ((ent k j1 U).re ^ 2 + (ent k j1 U).im ^ 2)) *
      ((ent k j0 U).re * (ent k j1 U).re + (ent k j0 U).im * (ent k j1 U).im)
  let g2 : Matrix.unitaryGroup (Fin D) ℂ → ℝ := fun U =>
    ((ent k j0 U).re * (ent k j1 U).re + (ent k j0 U).im * (ent k j1 U).im) ^ 2 -
      ((ent k j0 U).im * (ent k j1 U).re - (ent k j0 U).re * (ent k j1 U).im) ^ 2
  have cg1 : Continuous g1 := by fun_prop
  have cg2 : Continuous g2 := by fun_prop
  have hg1 : ∫ U, g1 U ∂(haarU (Fin D)) = 0 := by
    have hc : (-1 : ℂ) * star (-1 : ℂ) = 1 := by simp
    have := integral_mul_right_eq_self (μ := haarU (Fin D)) g1 (phU j0 (-1) hc)
    have hneg : ∀ U, g1 (U * phU j0 (-1) hc) = - g1 U := by
      intro U
      simp only [g1, ent_mul_phU, if_true, if_neg h10]
      simp; ring
    simp only [hneg, integral_neg] at this
    linarith
  have hg2 : ∫ U, g2 U ∂(haarU (Fin D)) = 0 := by
    have hc : Complex.I * star Complex.I = 1 := by simp
    have := integral_mul_right_eq_self (μ := haarU (Fin D)) g2 (phU j0 Complex.I hc)
    have hneg : ∀ U, g2 (U * phU j0 Complex.I hc) = - g2 U := by
      intro U
      simp only [g2, ent_mul_phU, if_true, if_neg h10]
      simp; ring
    simp only [hneg, integral_neg] at this
    linarith
  have hrot := integral_mul_right_eq_self (μ := haarU (Fin D)) (fun U => wt k j0 U ^ 2) (rotU j0 j1 h01)
  have hid : ∀ U, wt k j0 (U * rotU j0 j1 h01) ^ 2 =
      (81 * wt k j0 U ^ 2 + 256 * wt k j1 U ^ 2 + 576 * (wt k j0 U * wt k j1 U) + 48 * g1 U +
        288 * g2 U) / 625 := by
    intro U
    simp only [wt, ent_mul_rotU, g1, g2, Complex.normSq_apply]
    simp; ring
  simp only [hid] at hrot
  rw [integral_div, integral_add (by apply integrable_of_cont; fun_prop)
      (by apply integrable_of_cont; fun_prop),
    integral_add (by apply integrable_of_cont; fun_prop) (by apply integrable_of_cont; fun_prop),
    integral_add (by apply integrable_of_cont; fun_prop) (by apply integrable_of_cont; fun_prop),
    integral_add (by apply integrable_of_cont; fun_prop) (by apply integrable_of_cont; fun_prop),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, hg1, hg2, hA1] at hrot
  rw [← hA, ← hB] at hrot
  linarith

lemma int_sq_sum (k j0 j1 : Fin D) (h01 : j0 ≠ j1) (z : Fin D → ℝ) :
    ∫ U, (∑ j, z j * wt k j U) ^ 2 ∂(haarU (Fin D)) =
      (∫ U, wt k j0 U * wt k j1 U ∂(haarU (Fin D))) * (∑ j, z j) ^ 2 +
        ((∫ U, wt k j0 U ^ 2 ∂(haarU (Fin D))) - ∫ U, wt k j0 U * wt k j1 U ∂(haarU (Fin D))) *
          ∑ j, z j ^ 2 := by
  set A := ∫ U, wt k j0 U ^ 2 ∂(haarU (Fin D)) with hA
  set B := ∫ U, wt k j0 U * wt k j1 U ∂(haarU (Fin D)) with hB
  have hE : ∀ j l, ∫ U, wt k j U * wt k l U ∂(haarU (Fin D)) = B + if j = l then A - B else 0 := by
    intro j l
    by_cases hjl : j = l
    · subst hjl
      simp only [if_true]
      have e : ∫ U, wt k j U * wt k j U ∂(haarU (Fin D)) = A := by
        rw [hA, ← intA_eq k j0 j]; simp only [sq]
      rw [e]; ring
    · simp only [hjl, if_false, add_zero]
      exact intB_eq k j0 j1 h01 j l hjl
  calc ∫ U, (∑ j, z j * wt k j U) ^ 2 ∂(haarU (Fin D))
      = ∫ U, ∑ j, ∑ l, (z j * z l) * (wt k j U * wt k l U) ∂(haarU (Fin D)) := by
        congr 1; funext U
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => by ring))
    _ = ∑ j, ∑ l, (z j * z l) * ∫ U, wt k j U * wt k l U ∂(haarU (Fin D)) := by
        rw [integral_finsetSum _ (fun j _ => by apply integrable_of_cont; fun_prop)]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [integral_finsetSum _ (fun l _ => by apply integrable_of_cont; fun_prop)]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [integral_const_mul]
    _ = ∑ j, ∑ l, (z j * z l) * (B + if j = l then A - B else 0) := by
        simp only [hE]
    _ = B * (∑ j, z j) ^ 2 + (A - B) * ∑ j, z j ^ 2 := by
        have : ∀ j, ∑ l, (z j * z l) * (B + if j = l then A - B else 0) =
            B * z j * ∑ l, z l + (A - B) * z j ^ 2 := by
          intro j
          simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, if_true]
          rw [Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl (fun l _ => by ring)
          · ring
        simp only [this, Finset.sum_add_distrib]
        rw [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl (fun j _ => by ring)

lemma row_second_moment (hD : 2 ≤ D) (k : Fin D) (z : Fin D → ℝ) (hz0 : ∑ j, z j = 0)
    (hz2 : ∀ j, z j ^ 2 = 1) :
    ∫ U, (∑ j, z j * wt k j U) ^ 2 ∂(haarU (Fin D)) = 1 / ((D : ℝ) + 1) := by
  set j0 : Fin D := ⟨0, by omega⟩
  set j1 : Fin D := ⟨1, by omega⟩
  have h01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
  have hAB := intA_eq_two_intB k j0 j1 h01
  have h1 := int_sq_sum k j0 j1 h01 (fun _ => 1)
  have hz := int_sq_sum k j0 j1 h01 z
  simp only [one_mul, sum_wt, one_pow, integral_const, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, probReal_univ] at h1
  rw [hz, hz0, hAB]
  simp only [hz2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hAB] at h1
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  field_simp
  nlinarith [h1]


/-! ## Key bound -/

lemma trace_conj_eq (P : Matrix (Fin D) (Fin D) ℂ) (hP : P.IsHermitian) (Zm : Matrix (Fin D) (Fin D) ℂ)
    (U : Matrix.unitaryGroup (Fin D) ℂ) :
    (P * ((U : Matrix (Fin D) (Fin D) ℂ) * Zm * star (U : Matrix (Fin D) (Fin D) ℂ))).trace =
      (Matrix.diagonal (RCLike.ofReal ∘ hP.eigenvalues) *
        (((star hP.eigenvectorUnitary * U : Matrix.unitaryGroup (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) *
          Zm * star ((star hP.eigenvectorUnitary * U : Matrix.unitaryGroup (Fin D) ℂ) :
            Matrix (Fin D) (Fin D) ℂ))).trace := by
  set V : Matrix (Fin D) (Fin D) ℂ := (hP.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) with hV
  set Λ : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hP.eigenvalues)
  have hspec : P = V * Λ * star V := by
    have := hP.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hc : ((star hP.eigenvectorUnitary * U : Matrix.unitaryGroup (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)
      = star V * (U : Matrix (Fin D) (Fin D) ℂ) := rfl
  rw [hc, star_mul, star_star]
  calc (P * ((U : Matrix (Fin D) (Fin D) ℂ) * Zm * star (U : Matrix (Fin D) (Fin D) ℂ))).trace
      = (V * (Λ * star V * ((U : Matrix (Fin D) (Fin D) ℂ) * Zm *
          star (U : Matrix (Fin D) (Fin D) ℂ)))).trace := by
        rw [hspec]; simp only [Matrix.mul_assoc]
    _ = (Λ * star V * ((U : Matrix (Fin D) (Fin D) ℂ) * Zm *
          star (U : Matrix (Fin D) (Fin D) ℂ)) * V).trace := by rw [Matrix.trace_mul_comm]
    _ = _ := by simp only [Matrix.mul_assoc]

lemma trace_diag_conj (lam : Fin D → ℝ) (z : Fin D → ℝ) (W : Matrix.unitaryGroup (Fin D) ℂ) :
    (Matrix.diagonal (RCLike.ofReal ∘ lam) *
        ((W : Matrix (Fin D) (Fin D) ℂ) * Matrix.diagonal (fun j => (z j : ℂ)) *
          star (W : Matrix (Fin D) (Fin D) ℂ))).trace.re =
      ∑ k, lam k * ∑ j, z j * wt k j W := by
  have h1 : ∀ k, ((W : Matrix (Fin D) (Fin D) ℂ) * Matrix.diagonal (fun j => (z j : ℂ)) *
      star (W : Matrix (Fin D) (Fin D) ℂ)) k k = ∑ j, ((z j * wt k j W : ℝ) : ℂ) := by
    intro k
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.mul_diagonal, Matrix.star_apply]
    simp only [wt, ent]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [RCLike.star_def]
    ring
  have h2 : (Matrix.diagonal (RCLike.ofReal ∘ lam) *
        ((W : Matrix (Fin D) (Fin D) ℂ) * Matrix.diagonal (fun j => (z j : ℂ)) *
          star (W : Matrix (Fin D) (Fin D) ℂ))).trace =
      ((∑ k, lam k * ∑ j, z j * wt k j W : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, h1, Function.comp]
    push_cast
    rfl
  rw [h2, Complex.ofReal_re]


lemma key_bound (hD : 2 ≤ D) (z : Fin D → ℝ) (hz0 : ∑ j, z j = 0) (hz2 : ∀ j, z j ^ 2 = 1)
    (P : Matrix (Fin D) (Fin D) ℂ) (hP : P.PosSemidef) :
    ∫ U, ((P * ((U : Matrix (Fin D) (Fin D) ℂ) * Matrix.diagonal (fun j => (z j : ℂ)) *
        star (U : Matrix (Fin D) (Fin D) ℂ))).trace.re) ^ 2 ∂(haarU (Fin D)) ≤
      (P.trace.re) ^ 2 / ((D : ℝ) + 1) := by
  have hH := hP.isHermitian
  set lam := hH.eigenvalues with hlamdef
  have hlam : ∀ k, 0 ≤ lam k := hP.eigenvalues_nonneg
  set h : Matrix.unitaryGroup (Fin D) ℂ → ℝ := fun W => ∑ k, lam k * ∑ j, z j * wt k j W with hh
  have hpt : ∀ U : Matrix.unitaryGroup (Fin D) ℂ,
      ((P * ((U : Matrix (Fin D) (Fin D) ℂ) * Matrix.diagonal (fun j => (z j : ℂ)) *
        star (U : Matrix (Fin D) (Fin D) ℂ))).trace.re) ^ 2 =
        h (star hH.eigenvectorUnitary * U) ^ 2 := by
    intro U; rw [trace_conj_eq P hH, trace_diag_conj]
  simp only [hpt]
  rw [integral_mul_left_eq_self (fun W => h W ^ 2) (star hH.eigenvectorUnitary)]
  have htr : P.trace.re = ∑ k, lam k := by
    rw [hH.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp [hlamdef]
  set S := ∑ k, lam k with hS
  have hcs : ∀ W, h W ^ 2 ≤ S * ∑ k, lam k * (∑ j, z j * wt k j W) ^ 2 := by
    intro W
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => Real.sqrt (lam k))
      (fun k => Real.sqrt (lam k) * ∑ j, z j * wt k j W)
    have e1 : ∀ k, Real.sqrt (lam k) * (Real.sqrt (lam k) * ∑ j, z j * wt k j W) =
        lam k * ∑ j, z j * wt k j W := by
      intro k; rw [← mul_assoc, Real.mul_self_sqrt (hlam k)]
    have e2 : ∀ k, Real.sqrt (lam k) ^ 2 = lam k := fun k => Real.sq_sqrt (hlam k)
    have e3 : ∀ k, (Real.sqrt (lam k) * ∑ j, z j * wt k j W) ^ 2 =
        lam k * (∑ j, z j * wt k j W) ^ 2 := by
      intro k; rw [mul_pow, Real.sq_sqrt (hlam k)]
    simp only [e1, e2, e3] at this
    exact this
  have hint1 : Integrable (fun W => h W ^ 2) (haarU (Fin D)) := by
    apply integrable_of_cont; simp only [hh]; fun_prop
  have hint2 : Integrable (fun W => S * ∑ k, lam k * (∑ j, z j * wt k j W) ^ 2) (haarU (Fin D)) := by
    apply integrable_of_cont; fun_prop
  calc ∫ W, h W ^ 2 ∂(haarU (Fin D))
      ≤ ∫ W, S * ∑ k, lam k * (∑ j, z j * wt k j W) ^ 2 ∂(haarU (Fin D)) :=
        integral_mono hint1 hint2 hcs
    _ = S * ∑ k, lam k * ∫ W, (∑ j, z j * wt k j W) ^ 2 ∂(haarU (Fin D)) := by
        rw [integral_const_mul, integral_finsetSum _ (fun k _ => by apply integrable_of_cont; fun_prop)]
        congr 1
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [integral_const_mul]
    _ = S * ∑ k, lam k * (1 / ((D : ℝ) + 1)) := by
        simp only [row_second_moment hD _ z hz0 hz2]
    _ = (P.trace.re) ^ 2 / ((D : ℝ) + 1) := by
        rw [← Finset.sum_mul, ← hS, htr]; ring


/-! ## Attack reduction helpers -/

open UntelegraphableEnc

lemma piKron_mul' {J : Type} [Fintype J] [DecidableEq J] {κ : J → Type} [∀ j, Fintype (κ j)]
    (A B : (j : J) → Matrix (κ j) (κ j) ℂ) :
    piKron A * piKron B = piKron (fun j => A j * B j) := by
  ext x z
  simp only [piKron, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.prod_mul_distrib]

lemma trace_piKron' {J : Type} [Fintype J] [DecidableEq J] {κ : J → Type} [∀ j, Fintype (κ j)]
    (A : (j : J) → Matrix (κ j) (κ j) ℂ) :
    (piKron A).trace = ∏ j, (A j).trace := by
  simp only [Matrix.trace, Matrix.diag, piKron]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma trace_tensorPow_one {n : ℕ} (Q : Matrix (Fin 1 → Fin n) (Fin 1 → Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    (Q * tensorPow 1 M).trace =
      (Q.submatrix (Equiv.funUnique (Fin 1) (Fin n)).symm (Equiv.funUnique (Fin 1) (Fin n)).symm *
        M).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorPow, Fin.prod_univ_one,
    Matrix.submatrix_apply]
  rw [← (Equiv.funUnique (Fin 1) (Fin n)).symm.sum_comp]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← (Equiv.funUnique (Fin 1) (Fin n)).symm.sum_comp]
  rfl

lemma trace_rank1 {n : ℕ} (P W : Matrix (Fin n) (Fin n) ℂ) (x0 : Fin n) :
    (P * (W * Matrix.single x0 x0 1 * star W)).trace =
      star (fun a => W a x0) ⬝ᵥ (P *ᵥ (fun a => W a x0)) := by
  have h0 : W * Matrix.single x0 x0 1 = Matrix.of (fun b j => if j = x0 then W b x0 else 0) := by
    ext b j
    rw [Matrix.mul_apply, Finset.sum_eq_single x0]
    · by_cases h : j = x0
      · subst h; simp [Matrix.single_apply]
      · simp [Matrix.single_apply, h, Ne.symm h]
    · intro i _ hi; simp [Matrix.single_apply, Ne.symm hi]
    · simp
  have h1 : W * Matrix.single x0 x0 1 * star W = Matrix.of (fun b a => W b x0 * star (W a x0)) := by
    rw [h0]
    ext b a
    simp [Matrix.mul_apply, Matrix.star_apply]
  rw [h1]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

lemma int_abs_le_sqrt {f : Matrix.unitaryGroup (Fin D) ℂ → ℝ} (hf : Continuous f) :
    ∫ U, |f U| ∂(haarU (Fin D)) ≤ Real.sqrt (∫ U, f U ^ 2 ∂(haarU (Fin D))) := by
  set c := ∫ U, |f U| ∂(haarU (Fin D)) with hc
  have hc0 : 0 ≤ c := integral_nonneg (fun U => abs_nonneg _)
  have h0 : 0 ≤ ∫ U, (|f U| - c) ^ 2 ∂(haarU (Fin D)) := integral_nonneg (fun U => sq_nonneg _)
  have hexp : ∀ U, (|f U| - c) ^ 2 = f U ^ 2 + (-2 * c) * |f U| + c ^ 2 := by
    intro U; rw [sub_sq, sq_abs]; ring
  simp only [hexp] at h0
  rw [integral_add (by apply integrable_of_cont; fun_prop) (integrable_const _),
    integral_add (by apply integrable_of_cont; fun_prop) (by apply integrable_of_cont; fun_prop),
    integral_const_mul, integral_const] at h0
  simp only [probReal_univ, smul_eq_mul, one_mul] at h0
  rw [← hc] at h0
  apply Real.le_sqrt_of_sq_le
  nlinarith


def zr (r : ℕ) (j : Fin (r * 2)) : ℝ := if (j : ℕ) / r = 0 then 1 else -1

lemma div_lt_two (r : ℕ) (hr : 1 ≤ r) (j : Fin (r * 2)) : (j : ℕ) / r = 0 ∨ (j : ℕ) / r = 1 := by
  have h : (j : ℕ) / r < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by have := j.2; linarith)
  generalize (j : ℕ) / r = q at h ⊢
  omega

lemma zr_sq (r : ℕ) (j : Fin (r * 2)) : zr r j ^ 2 = 1 := by
  unfold zr; split_ifs <;> norm_num

lemma zr_sum (r : ℕ) (hr : 1 ≤ r) : ∑ j : Fin (r * 2), zr r j = 0 := by
  unfold zr
  rw [Fin.sum_univ_eq_sum_range (fun j => if j / r = 0 then (1:ℝ) else -1) (r * 2), mul_two,
    Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range r, (if x / r = 0 then (1:ℝ) else -1) = ∑ x ∈ Finset.range r, (1:ℝ) :=
    Finset.sum_congr rfl (fun x hx => by rw [if_pos (Nat.div_eq_of_lt (Finset.mem_range.mp hx))])
  have h2 : ∑ x ∈ Finset.range r, (if (r + x) / r = 0 then (1:ℝ) else -1) =
      ∑ x ∈ Finset.range r, (-1:ℝ) :=
    Finset.sum_congr rfl (fun x _ => by
      rw [if_neg]; exact Nat.pos_iff_ne_zero.mp (Nat.div_pos (by omega) (by omega)))
  rw [h1, h2]; simp

lemma haarSigma_add (r : ℕ) (hr : 1 ≤ r) :
    haarSigma r 2 0 + haarSigma r 2 1 = (r : ℂ)⁻¹ • (1 : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ) := by
  ext a b
  simp only [haarSigma, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    rcases div_lt_two r hr a with h | h <;> simp [h]
  · simp [hab]

lemma haarSigma_sub (r : ℕ) (hr : 1 ≤ r) :
    haarSigma r 2 0 - haarSigma r 2 1 =
      (r : ℂ)⁻¹ • Matrix.diagonal (fun j => ((zr r j : ℝ) : ℂ)) := by
  ext a b
  simp only [haarSigma, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, zr]
  by_cases hab : a = b
  · subst hab
    rcases div_lt_two r hr a with h | h <;> simp [h]
  · simp [hab]

lemma two_outcome_bound (c0 c1 q0 q1 : ℂ) (h0 : 0 ≤ q0) (h1 : 0 ≤ q1) (hs : q0 + q1 = 1) :
    (c0 * q0).re + (c1 * q1).re ≤ max c0.re c1.re := by
  obtain ⟨h0r, h0i⟩ := Complex.nonneg_iff.mp h0
  obtain ⟨h1r, h1i⟩ := Complex.nonneg_iff.mp h1
  have hsr := congrArg Complex.re hs
  simp only [Complex.add_re, Complex.one_re] at hsr
  simp only [Complex.mul_re, ← h0i, ← h1i, mul_zero, sub_zero]
  calc c0.re * q0.re + c1.re * q1.re
      ≤ max c0.re c1.re * q0.re + max c0.re c1.re * q1.re :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) h0r)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) h1r)
    _ = max c0.re c1.re := by rw [← mul_add, hsr, mul_one]

lemma max_eq_half (a b : ℝ) : max a b = (a + b) / 2 + |a - b| / 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring


lemma q_nonneg {b : Fin 1 → ℕ} (Pm : (i : Fin 1) → Matrix (Fin (b i)) (Fin (b i)) ℂ)
    (hPm : (Pm 0).PosSemidef) (W : (i : Fin 1) → Matrix (Fin (b i)) (Fin (b i)) ℂ)
    (x : RecvSpace b) :
    0 ≤ (piKron Pm * piKron (fun i => W i * Matrix.single (x i) (x i) 1 * star (W i))).trace := by
  rw [piKron_mul', trace_piKron', Fin.prod_univ_one, trace_rank1]
  exact hPm.dotProduct_mulVec_nonneg _

lemma q_sum {b : Fin 1 → ℕ} (P0 P1 : (i : Fin 1) → Matrix (Fin (b i)) (Fin (b i)) ℂ)
    (hs : P0 0 + P1 0 = 1) (W : (i : Fin 1) → Matrix.unitaryGroup (Fin (b i)) ℂ)
    (x : RecvSpace b) :
    (piKron P0 * piKron (fun i => (W i : Matrix (Fin (b i)) (Fin (b i)) ℂ) * Matrix.single (x i) (x i) 1 *
        star (W i : Matrix (Fin (b i)) (Fin (b i)) ℂ))).trace +
      (piKron P1 * piKron (fun i => (W i : Matrix (Fin (b i)) (Fin (b i)) ℂ) * Matrix.single (x i) (x i) 1 *
        star (W i : Matrix (Fin (b i)) (Fin (b i)) ℂ))).trace = 1 := by
  rw [piKron_mul', piKron_mul', trace_piKron', trace_piKron', Fin.prod_univ_one, Fin.prod_univ_one,
    ← Matrix.trace_add, ← Matrix.add_mul, hs, Matrix.one_mul, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc]
  have hu : star (W 0 : Matrix (Fin (b 0)) (Fin (b 0)) ℂ) * (W 0 : Matrix (Fin (b 0)) (Fin (b 0)) ℂ) = 1 :=
    congrArg Subtype.val (Unitary.star_mul_self (W 0))
  rw [hu, Matrix.one_mul]
  simp [Matrix.trace, Matrix.single_apply]


lemma pointwise (r : ℕ) (A : AttackData (haarQECM r 2) 1 1) (m0 m1 : (haarQECM r 2).M)
    (h01 : m0 ≠ m1) (hM0 : A.M0 = {m0, m1}) (hpovm : ∀ i k, IsPOVMOn A.M0 (A.P i k))
    (P' : RecvSpace A.b → Matrix (Fin 1 → (haarQECM r 2).ι) (Fin 1 → (haarQECM r 2).ι) ℂ)
    (W : (i : Fin 1) → Matrix.unitaryGroup (Fin (A.b i)) ℂ)
    (hΦ : ∀ ρ, A.Φ ρ = ∑ x : RecvSpace A.b, (P' x * ρ).trace •
      piKron (fun i => (W i : Matrix (Fin (A.b i)) (Fin (A.b i)) ℂ) * Matrix.single (x i) (x i) 1 *
        star (W i : Matrix (Fin (A.b i)) (Fin (A.b i)) ℂ)))
    (U : (haarQECM r 2).K) :
    ((A.M0.card : ℝ)⁻¹ * ∑ m ∈ A.M0,
      ((piKron (fun i => A.P i U m) * A.Φ (tensorPow 1 ((haarQECM r 2).σ U m))).trace).re) ≤
      (1 / 2) * ∑ x : RecvSpace A.b,
        max ((P' x * tensorPow 1 ((haarQECM r 2).σ U m0)).trace.re)
            ((P' x * tensorPow 1 ((haarQECM r 2).σ U m1)).trace.re) := by
  have hsum := (hpovm 0 U).2
  have hpsd := (hpovm 0 U).1
  rw [hM0, Finset.sum_pair h01] at hsum
  rw [hM0] at hpsd
  rw [hM0, Finset.card_pair h01, Finset.sum_pair h01]
  simp only [hΦ, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_sum]
  rw [← Finset.sum_add_distrib]
  have h12 : ((2 : ℕ) : ℝ)⁻¹ = 1 / 2 := by norm_num
  rw [h12]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro x _
  apply two_outcome_bound
  · exact q_nonneg _ (hpsd m0 (by simp)) _ x
  · exact q_nonneg _ (hpsd m1 (by simp)) _ x
  · exact q_sum (fun i => A.P i U m0) (fun i => A.P i U m1) hsum W x


lemma sum_ab (r : ℕ) (hr : 1 ≤ r) {X : Type} [Fintype X] (Q : X → Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ)
    (hQsum : ∑ x, Q x = 1) (U : Matrix.unitaryGroup (Fin (r * 2)) ℂ) :
    ∑ x, ((Q x * ((U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ) * haarSigma r 2 0 *
        star (U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ))).trace.re +
      (Q x * ((U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ) * haarSigma r 2 1 *
        star (U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ))).trace.re) = 2 := by
  have h : ∀ x, (Q x * ((U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ) * haarSigma r 2 0 *
        star (U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ))).trace.re +
      (Q x * ((U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ) * haarSigma r 2 1 *
        star (U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ))).trace.re =
      (Q x * ((U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ) * (haarSigma r 2 0 + haarSigma r 2 1) *
        star (U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ))).trace.re := by
    intro x
    rw [← Complex.add_re, ← Matrix.trace_add, Matrix.mul_add (U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ),
      Matrix.add_mul, Matrix.mul_add]
  simp only [h]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hQsum, Matrix.one_mul,
    haarSigma_add r hr, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul]
  have hu : (U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ) * star (U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ) = 1 :=
    congrArg Subtype.val (Unitary.mul_star_self U)
  rw [hu, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  push_cast
  rw [show (r : ℂ)⁻¹ * ((r : ℂ) * 2) = 2 by field_simp]
  simp

lemma diff_ab (r : ℕ) (hr : 1 ≤ r) (Qx : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ)
    (U : Matrix.unitaryGroup (Fin (r * 2)) ℂ) :
    (Qx * ((U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ) * haarSigma r 2 0 *
        star (U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ))).trace.re -
      (Qx * ((U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ) * haarSigma r 2 1 *
        star (U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ))).trace.re =
      (r : ℝ)⁻¹ * (Qx * ((U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ) *
        Matrix.diagonal (fun j => ((zr r j : ℝ) : ℂ)) *
        star (U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ))).trace.re := by
  have e : (U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ) * haarSigma r 2 0 *
        star (U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ) -
      (U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ) * haarSigma r 2 1 *
        star (U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ) =
      (U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ) * (haarSigma r 2 0 - haarSigma r 2 1) *
        star (U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub, e,
    haarSigma_sub r hr, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]
  rw [show ((r : ℂ))⁻¹ = (((r : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]

lemma abs_int_bound (r : ℕ) (hr : 1 ≤ r) (Qx : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ)
    (hQ : Qx.PosSemidef) :
    ∫ U, |(Qx * ((U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ) * haarSigma r 2 0 *
        star (U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ))).trace.re -
      (Qx * ((U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ) * haarSigma r 2 1 *
        star (U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ))).trace.re| ∂(haarU (Fin (r * 2))) ≤
      (r : ℝ)⁻¹ * Qx.trace.re / Real.sqrt (((r * 2 : ℕ) : ℝ) + 1) := by
  simp only [diff_ab r hr Qx]
  have hcont : Continuous fun U : Matrix.unitaryGroup (Fin (r * 2)) ℂ =>
      (r : ℝ)⁻¹ * (Qx * ((U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ) *
        Matrix.diagonal (fun j => ((zr r j : ℝ) : ℂ)) *
        star (U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ))).trace.re := by fun_prop
  refine (int_abs_le_sqrt hcont).trans ?_
  have hkey := key_bound (D := r * 2) (by omega) (zr r) (zr_sum r hr) (zr_sq r) Qx hQ
  have htr0 : 0 ≤ Qx.trace.re := by
    have := hQ.trace_nonneg
    exact (Complex.nonneg_iff.mp this).1
  simp only [mul_pow]
  rw [integral_const_mul]
  have hD : (0 : ℝ) < ((r * 2 : ℕ) : ℝ) + 1 := by positivity
  calc Real.sqrt ((r : ℝ)⁻¹ ^ 2 * ∫ U, (Qx * ((U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ) *
        Matrix.diagonal (fun j => ((zr r j : ℝ) : ℂ)) *
        star (U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ))).trace.re ^ 2 ∂(haarU (Fin (r * 2))))
      ≤ Real.sqrt ((r : ℝ)⁻¹ ^ 2 * (Qx.trace.re ^ 2 / (((r * 2 : ℕ) : ℝ) + 1))) := by
        apply Real.sqrt_le_sqrt
        exact mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = (r : ℝ)⁻¹ * Qx.trace.re / Real.sqrt (((r * 2 : ℕ) : ℝ) + 1) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
          Real.sqrt_sq (by positivity), Real.sqrt_sq htr0]
        ring


lemma attack_bound (r : ℕ) (hr : 1 ≤ r) (A : AttackData (haarQECM r 2) 1 1)
    (hA : IsCloningAttack 2 measChannels A) :
    cloningProb A ≤ 1 / 2 + 1 / (2 * Real.sqrt (((r * 2 : ℕ) : ℝ) + 1)) := by
  obtain ⟨hcard, hpovm, -, -, hF⟩ := hA
  obtain ⟨P', W, hP', hΦ⟩ := hF
  set m0 : (haarQECM r 2).M := (0 : Fin 2) with hm0
  set m1 : (haarQECM r 2).M := (1 : Fin 2) with hm1
  have h01 : m0 ≠ m1 := by
    show (0 : Fin 2) ≠ 1
    decide
  have hM0 : A.M0 = {m0, m1} := by
    apply Finset.eq_of_subset_of_card_le
    · intro m _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have : ∀ m : Fin 2, m = 0 ∨ m = 1 := by decide
      exact this m
    · rw [Finset.card_pair h01, hcard]
  set e := Equiv.funUnique (Fin 1) (Fin (r * 2)) with he
  let P'' : RecvSpace A.b → Matrix (Fin 1 → Fin (r * 2)) (Fin 1 → Fin (r * 2)) ℂ := fun x => P' x
  have hP''1 : ∀ x, (P'' x).PosSemidef := fun x => hP'.1 x
  have hP''2 : ∑ x, P'' x = 1 := hP'.2
  set Q : RecvSpace A.b → Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ :=
    fun x => Matrix.submatrix (P'' x) e.symm e.symm with hQ
  have hQpsd : ∀ x, (Q x).PosSemidef := fun x => (hP''1 x).submatrix _
  have hQsum : ∑ x, Q x = 1 := by
    ext a c
    have h := congrFun (congrFun hP''2 (e.symm a)) (e.symm c)
    simp only [Matrix.sum_apply] at h ⊢
    simp only [hQ, Matrix.submatrix_apply]
    rw [h]
    simp [Matrix.one_apply, e.symm.injective.eq_iff]
  have hQtr : ∑ x, (Q x).trace.re = ((r * 2 : ℕ) : ℝ) := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, hQsum, Matrix.trace_one, Fintype.card_fin]
    simp
  set a : RecvSpace A.b → Matrix.unitaryGroup (Fin (r * 2)) ℂ → ℝ := fun x U =>
    (Q x * ((U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ) * haarSigma r 2 0 *
      star (U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ))).trace.re with ha
  set b : RecvSpace A.b → Matrix.unitaryGroup (Fin (r * 2)) ℂ → ℝ := fun x U =>
    (Q x * ((U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ) * haarSigma r 2 1 *
      star (U : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ))).trace.re with hb
  have ca : ∀ x, Continuous (a x) := fun x => by simp only [ha]; fun_prop
  have cb : ∀ x, Continuous (b x) := fun x => by simp only [hb]; fun_prop
  have hpt : ∀ U : Matrix.unitaryGroup (Fin (r * 2)) ℂ,
      ((A.M0.card : ℝ)⁻¹ * ∑ m ∈ A.M0,
        ((piKron (fun i => A.P i U m) * A.Φ (tensorPow 1 ((haarQECM r 2).σ U m))).trace).re) ≤
        (1 / 2) * ∑ x, max (a x U) (b x U) := by
    intro U
    have h := pointwise r A m0 m1 h01 hM0 hpovm P' W hΦ U
    have e0 : ∀ x, (P' x * tensorPow 1 ((haarQECM r 2).σ U m0)).trace.re = a x U :=
      fun x => congrArg Complex.re (trace_tensorPow_one (n := r * 2) (P'' x) _)
    have e1 : ∀ x, (P' x * tensorPow 1 ((haarQECM r 2).σ U m1)).trace.re = b x U :=
      fun x => congrArg Complex.re (trace_tensorPow_one (n := r * 2) (P'' x) _)
    simp only [e0, e1] at h
    exact h
  have hpos : (0 : ℝ) ≤ 1 / 2 + 1 / (2 * Real.sqrt (((r * 2 : ℕ) : ℝ) + 1)) := by positivity
  show ∫ U : Matrix.unitaryGroup (Fin (r * 2)) ℂ, ((A.M0.card : ℝ)⁻¹ * ∑ m ∈ A.M0,
      ((piKron (fun i => A.P i U m) * A.Φ (tensorPow 1 ((haarQECM r 2).σ U m))).trace).re)
      ∂(haarU (Fin (r * 2))) ≤ _
  by_cases hint : Integrable (fun U : Matrix.unitaryGroup (Fin (r * 2)) ℂ =>
      ((A.M0.card : ℝ)⁻¹ * ∑ m ∈ A.M0,
        ((piKron (fun i => A.P i U m) * A.Φ (tensorPow 1 ((haarQECM r 2).σ U m))).trace).re))
      (haarU (Fin (r * 2)))
  swap
  · rw [integral_undef hint]; exact hpos
  have hG : Integrable (fun U => (1 / 2 : ℝ) * ∑ x, max (a x U) (b x U)) (haarU (Fin (r * 2))) := by
    apply integrable_of_cont
    have : ∀ x, Continuous fun U => max (a x U) (b x U) := fun x => (ca x).max (cb x)
    fun_prop
  refine (integral_mono hint hG hpt).trans ?_
  have hab : ∀ x, Integrable (fun U => a x U + b x U) (haarU (Fin (r * 2))) :=
    fun x => integrable_of_cont ((ca x).add (cb x))
  have habs' : ∀ x, Integrable (fun U => |a x U - b x U|) (haarU (Fin (r * 2))) :=
    fun x => integrable_of_cont (((ca x).sub (cb x)).abs)
  have hx : ∀ x, ∫ U, max (a x U) (b x U) ∂(haarU (Fin (r * 2))) =
      (∫ U, (a x U + b x U) ∂(haarU (Fin (r * 2)))) / 2 +
        (∫ U, |a x U - b x U| ∂(haarU (Fin (r * 2)))) / 2 := by
    intro x
    simp only [max_eq_half]
    rw [integral_add ((hab x).div_const 2) ((habs' x).div_const 2), integral_div, integral_div]
  have hsumab : ∑ x, ∫ U, (a x U + b x U) ∂(haarU (Fin (r * 2))) = 2 := by
    rw [← integral_finsetSum _ (fun x _ => hab x)]
    have : ∀ U, ∑ x, (a x U + b x U) = 2 := fun U => sum_ab r hr Q hQsum U
    simp only [this, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have habs : ∀ x, ∫ U, |a x U - b x U| ∂(haarU (Fin (r * 2))) ≤
      (r : ℝ)⁻¹ * (Q x).trace.re / Real.sqrt (((r * 2 : ℕ) : ℝ) + 1) :=
    fun x => abs_int_bound r hr (Q x) (hQpsd x)
  have hmaxint : ∀ x, Integrable (fun U => max (a x U) (b x U)) (haarU (Fin (r * 2))) :=
    fun x => integrable_of_cont ((ca x).max (cb x))
  rw [integral_const_mul, integral_finsetSum _ (fun x _ => hmaxint x)]
  simp only [hx]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, hsumab]
  have hsq : 0 < Real.sqrt (((r * 2 : ℕ) : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hfin : ∑ x, ∫ U, |a x U - b x U| ∂(haarU (Fin (r * 2))) ≤
      (r : ℝ)⁻¹ * ((r * 2 : ℕ) : ℝ) / Real.sqrt (((r * 2 : ℕ) : ℝ) + 1) := by
    refine (Finset.sum_le_sum (fun x _ => habs x)).trans (le_of_eq ?_)
    rw [← Finset.sum_div, ← Finset.mul_sum, hQtr]
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have h2 : (r : ℝ)⁻¹ * ((r * 2 : ℕ) : ℝ) = 2 := by push_cast; field_simp
  rw [h2] at hfin
  have : (1 / 2 : ℝ) * (2 / 2 + (∑ x, ∫ U, |a x U - b x U| ∂(haarU (Fin (r * 2)))) / 2) ≤
      (1 / 2) * (2 / 2 + (2 / Real.sqrt (((r * 2 : ℕ) : ℝ) + 1)) / 2) := by
    gcongr
  refine this.trans (le_of_eq ?_)
  field_simp


lemma value_bound (r : ℕ) (hr : 1 ≤ r) :
    cloningValue (haarQECM r 2) 2 1 1 measChannels ≤
      1 / 2 + 1 / (2 * Real.sqrt (((r * 2 : ℕ) : ℝ) + 1)) := by
  unfold cloningValue
  exact Real.iSup_le (fun A => attack_bound r hr A.1 A.2) (by positivity)

lemma negligible_eta : Negligible (fun l : ℕ => 1 / (2 * Real.sqrt ((2 : ℝ) ^ l + 1))) := by
  intro c
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (2 * c) (r := (2 : ℝ)) (by norm_num)
  have hev := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N 1, fun l hl => ?_⟩
  have hlN : N ≤ l := le_trans (le_max_left _ _) hl
  have hl1 : 1 ≤ l := le_trans (le_max_right _ _) hl
  have h1 := hN l hlN
  have h2pos : (0 : ℝ) < 2 ^ l := by positivity
  have hlt : ((l : ℝ) ^ c) ^ 2 < (2 : ℝ) ^ l + 1 := by
    have : (l : ℝ) ^ (2 * c) < 2 ^ l := by
      rw [div_lt_one h2pos] at h1; exact h1
    calc ((l : ℝ) ^ c) ^ 2 = (l : ℝ) ^ (2 * c) := by rw [← pow_mul, mul_comm]
      _ < 2 ^ l := this
      _ < 2 ^ l + 1 := by linarith
  have hlc : (0 : ℝ) < (l : ℝ) ^ c := by
    have : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    positivity
  have hsq : (l : ℝ) ^ c < Real.sqrt ((2 : ℝ) ^ l + 1) :=
    Real.lt_sqrt_of_sq_lt hlt
  have hsqpos : 0 < Real.sqrt ((2 : ℝ) ^ l + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_of_pos (by positivity)]
  apply one_div_lt_one_div_of_lt hlc
  linarith

end

end W81

open UntelegraphableEnc in
theorem solution :
    (∀ d : ℕ, 2 ≤ d → Even d →
      cloningValue (haarQECM (d / 2) 2) 2 1 1 measChannels ≤
        1 / 2 + 1 / (2 * Real.sqrt ((d : ℝ) + 1))) ∧
    (∃ η : ℕ → ℝ, Negligible η ∧ ∀ l : ℕ, 1 ≤ l →
      cloningValue (haarQECM (2 ^ l / 2) 2) 2 1 1 measChannels ≤ 1 / 2 + η l) := by
  refine ⟨fun d hd hev => ?_, ⟨fun l => 1 / (2 * Real.sqrt ((2 : ℝ) ^ l + 1)), W81.negligible_eta,
    fun l hl => ?_⟩⟩
  · have h := W81.value_bound (d / 2) (by omega)
    have hd2 : d / 2 * 2 = d := Nat.div_mul_cancel (even_iff_two_dvd.mp hev)
    rw [hd2] at h
    exact h
  · have h := W81.value_bound (2 ^ l / 2) (Nat.one_le_iff_ne_zero.mpr (by
      have : 2 ≤ 2 ^ l := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl
      omega))
    have hd2 : 2 ^ l / 2 * 2 = 2 ^ l :=
      Nat.div_mul_cancel (dvd_pow_self 2 (by omega))
    rw [hd2] at h
    push_cast at h
    exact h
