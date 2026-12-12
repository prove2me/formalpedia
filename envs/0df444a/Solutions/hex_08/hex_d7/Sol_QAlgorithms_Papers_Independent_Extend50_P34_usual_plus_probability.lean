-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P34.usual_plus_probability
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:38:03.080918+00:00
-- url     : https://prove2.me/submissions/b6625286-19bd-493e-8c99-13b44bb837ed

import Definitions.hex_0f.hex_a7.Def_QAlgorithms_Papers_Independent_Extend50_P34
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections
import Theorems.hex_65.hex_75.Thm_KWSpectrum_Estimator_eq_17
import Theorems.hex_d3.hex_f1.Thm_KWSpectrum_Estimator_eq_20
import Theorems.hex_fc.hex_cd.Thm_MixedCloning_Optimal_hook_content
import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur
import Theorems.hex_cb.hex_00.Thm_IncoherentPurity_Adaptive_haar_moments
import Theorems.hex_95.hex_e6.Thm_QAlgorithms_Papers_Independent_Extend50_P34_schur_width_height_tails

noncomputable section
open scoped Matrix BigOperators ComplexOrder
open QAlgorithms QAlgorithms.Schur QAlgorithms.Papers.Independent.Extend50.P34
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer)
open MeasureTheory

set_option maxHeartbeats 2500000

namespace UsualPlusHaar

local instance (d : ℕ) : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.instMeasurableSpace
local instance (d : ℕ) : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) :=
  ⟨by change MeasurableSpace.comap _ (borel _) = _; rw [borel_comap]⟩

private def haar (d : ℕ) : Measure (Matrix.unitaryGroup (Fin d) ℂ) :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

local instance (d : ℕ) : IsProbabilityMeasure (haar d) := ⟨Measure.haarMeasure_self⟩

local instance (d : ℕ) : (haar d).IsMulLeftInvariant := by
  unfold haar
  infer_instance

abbrev Word (d n : ℕ) := Fin n → Fin d
abbrev Op (d n : ℕ) := Matrix (Word d n) (Word d n) ℂ
abbrev U (d : ℕ) := Matrix.unitaryGroup (Fin d) ℂ

private def hb (d : ℕ) : HaarBasis d where
  law := haar d
  probability := inferInstance
  invariant := by
    intro u
    exact map_mul_left_eq_self _ _

private def col {d : ℕ} (hd : 0 < d) (u : U d) : Fin d → ℂ := fun j => u.val j ⟨0, hd⟩

private theorem hc {d : ℕ} (hd : 0 < d) : Continuous (col hd : U d → Fin d → ℂ) :=
  continuous_pi fun j => continuous_subtype_val.matrix_elem j _

private theorem integralCol {d : ℕ} (hd : 0 < d) {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {f : (Fin d → ℂ) → A} (hf : Continuous f) :
    (∫ v, f v ∂pureHaar (hb d)) = ∫ u, f (col hd u) ∂haar d := by
  unfold pureHaar
  rw [dif_pos hd]
  exact integral_map (hc hd).measurable.aemeasurable hf.aestronglyMeasurable

private theorem coordMoment {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (∫ u : U d, Complex.normSq (col hd u ⟨0,hd⟩)^k ∂haar d) =
      (k.factorial : ℝ) / (∏ j : Fin k, ((d : ℝ) + j.val)) := by
  let z : Fin d := ⟨0,hd⟩
  let w : Word d k := fun _ => z
  have h := congrArg (fun A : Op d k => (A w w).re)
    (IncoherentPurity.Adaptive.haar_moments hd (hb d) k).2
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, IncoherentPurity.Adaptive.permutationOp,
    w, Function.comp_def, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Complex.ofReal_natCast,
    Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  have hfun : (fun v : Fin d → ℂ => IncoherentPurity.Adaptive.tensorPower (outer v) k (fun _ => z) (fun _ => z)) =
      fun v => (↑(Complex.normSq (v z)^k) : ℂ) := by
    funext v
    simp [IncoherentPurity.Adaptive.tensorPower, outer, Complex.mul_conj, ← Complex.ofReal_pow]
  rw [hfun] at h
  have hcont : Continuous (fun v : Fin d → ℂ => Complex.normSq (v z)^k) :=
    (Complex.continuous_normSq.comp (continuous_apply z)).pow _
  rw [integral_complex_ofReal, Complex.ofReal_re, integralCol hd hcont] at h
  simpa [div_eq_mul_inv, mul_comm, z] using h

private theorem tensor_mul {d : ℕ} (n : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    piKron n A * piKron n B = piKron n (A * B) := by
  classical
  ext x y
  simp only [piKron, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]
  simp

private theorem tensor_trace {d : ℕ} (n : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (piKron n A).trace = A.trace^n := by
  classical
  simp only [piKron, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
  rw [Finset.sum_pow']
  simp

private theorem tensor_adjoint {d : ℕ} (n : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (piKron n A)ᴴ = piKron n Aᴴ := by
  classical
  ext x y
  simp only [piKron, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

private theorem tensor_one (d n : ℕ) : piKron n (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  classical
  ext x y
  by_cases h : x = y
  · subst y; simp [piKron]
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ y i := by
      by_contra! hh
      exact h (funext hh)
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

private def omitZero (r : ℕ) : Matrix (Fin (r+1)) (Fin (r+1)) ℂ :=
  Matrix.diagonal fun i => if i = 0 then (0 : ℂ) else 1

private def B {r : ℕ} (u : U (r+1)) : Matrix (Fin (r+1)) (Fin (r+1)) ℂ :=
  u.val * omitZero r * u.valᴴ

private theorem B_eq {r : ℕ} (u : U (r+1)) :
    B u = 1 - outer (col (Nat.succ_pos r) u) := by
  let e : Matrix (Fin (r+1)) (Fin (r+1)) ℂ := Matrix.diagonal fun i => if i = 0 then 1 else 0
  have he : omitZero r + e = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i = 0 <;> simp [hi, e, omitZero]
    · simp [omitZero, e, hij]
  have hu : u.val * u.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp u.property
  have ht : u.val * e * u.valᴴ = outer (col (Nat.succ_pos r) u) := by
    ext i j
    rw [Matrix.mul_apply]
    simp [e, Matrix.mul_diagonal, ite_mul, mul_ite, col, outer]
  have hsum := congrArg (fun M => u.val * M * u.valᴴ) he
  simp only [Matrix.mul_add, Matrix.add_mul, mul_one, hu, ht, B] at hsum ⊢
  exact eq_sub_of_add_eq hsum

private theorem B_adjoint {r : ℕ} (u : U (r+1)) : (B u)ᴴ = B u := by
  unfold B
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  have h : (omitZero r)ᴴ = omitZero r := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i = 0 <;> simp [omitZero, Matrix.conjTranspose_apply, hi]
    · simp [omitZero, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  rw [h]

private theorem B_trace_mul {r : ℕ} (u : U (r+1)) :
    (omitZero r * B u).trace = (↑((r : ℝ) - 1 + Complex.normSq (col (Nat.succ_pos r) u 0)) : ℂ) := by
  rw [B_eq, Matrix.mul_sub, mul_one, Matrix.trace_sub]
  have hcol : ∑ i, Complex.normSq (col (Nat.succ_pos r) u i) = 1 := by
    have hu : u.valᴴ * u.val = 1 := Matrix.mem_unitaryGroup_iff'.mp u.property
    have h := congrArg (fun A : Matrix (Fin (r+1)) (Fin (r+1)) ℂ => (A 0 0).re) hu
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum, col] at h ⊢
    have hp (i : Fin (r+1)) : (star (u.val i 0) * u.val i 0).re = Complex.normSq (u.val i 0) := by
      rw [mul_comm, show star (u.val i 0) = starRingEnd ℂ (u.val i 0) from rfl,
        Complex.mul_conj, Complex.ofReal_re]
    simpa only [hp, show (⟨0, Nat.succ_pos r⟩ : Fin (r+1)) = 0 from Fin.ext rfl] using h
  have hcol' := hcol
  rw [Fin.sum_univ_succ] at hcol'
  rw [show (omitZero r).trace = (r : ℂ) by
    simp [omitZero, Matrix.trace, Fin.sum_univ_succ, Fin.succ_ne_zero]]
  have htrace : (omitZero r * outer (col (Nat.succ_pos r) u)).trace =
      (↑(∑ i : Fin r, Complex.normSq (col (Nat.succ_pos r) u i.succ)) : ℂ) := by
    simp [omitZero, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Fin.sum_univ_succ,
      Fin.succ_ne_zero, outer, Complex.mul_conj, Complex.ofReal_sum]
  rw [htrace, ← Complex.ofReal_natCast, ← Complex.ofReal_sub]
  congr 1
  linarith

private theorem continuous_B {r : ℕ} : Continuous (B : U (r+1) → _) := by
  unfold B
  exact (continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.matrix_conjTranspose

private theorem continuous_tensor {d n : ℕ} : Continuous (piKron n : Matrix (Fin d) (Fin d) ℂ → Op d n) := by
  apply continuous_matrix
  intro x y
  change Continuous (fun A : Matrix (Fin d) (Fin d) ℂ => ∏ i : Fin n, A (x i) (y i))
  exact continuous_finsetProd _ fun i _ => continuous_apply_apply _ _


private def meanTensor (r n : ℕ) : Op (r+1) n :=
  Matrix.of fun i j => ∫ u : U (r+1), piKron n (B u) i j ∂haar (r+1)

private theorem int_cont {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : U (r+1) → E} (hf : Continuous f) : Integrable f (haar (r+1)) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem mean_trace_mul {r n : ℕ} (A : Op (r+1) n) :
    (A * meanTensor r n).trace = ∫ u : U (r+1), (A * piKron n (B u)).trace ∂haar (r+1) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, meanTensor, Matrix.of_apply]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · exact fun j _ => int_cont (continuous_const.mul ((continuous_tensor.comp continuous_B).matrix_elem j i))
  · exact fun i _ => int_cont (continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((continuous_tensor.comp continuous_B).matrix_elem j i))

private theorem weight_of_rotation {r n : ℕ} (Z : Partition (r+1) n) (u : U (r+1)) :
    (isotypicProjector Z * piKron n (B u)).trace =
      (isotypicProjector Z * piKron n (omitZero r)).trace := by
  let P := isotypicProjector Z
  let C := piKron n (u : Matrix (Fin (r+1)) (Fin (r+1)) ℂ)
  have hc : Commute P C := (KWSpectrum.Estimator.eq_2_4_projections Z).2.2.2.2.2.1 _
  have hu : (u.val)ᴴ * u.val = 1 := Matrix.mem_unitaryGroup_iff'.mp u.property
  have hv : Cᴴ * C = 1 := by
    dsimp [C]
    rw [tensor_adjoint, tensor_mul, hu, tensor_one]
  rw [B, ← tensor_mul, ← tensor_mul, ← tensor_adjoint]
  change (P * (C * piKron n (omitZero r) * Cᴴ)).trace = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc.eq, Matrix.trace_mul_cycle, ← Matrix.mul_assoc Cᴴ C P, hv, one_mul]

private theorem mean_square {r n : ℕ} :
    ((meanTensor r n) * meanTensor r n).trace =
      (↑(∫ u : U (r+1), ((r : ℝ)-1+Complex.normSq (col (Nat.succ_pos r) u 0))^n
        ∂haar (r+1)) : ℂ) := by
  rw [mean_trace_mul]
  have hrot (u v : U (r+1)) :
      (piKron n (B v) * piKron n (B u)).trace =
        (piKron n (omitZero r) * piKron n (B (v⁻¹ * u))).trace := by
    rw [tensor_mul, tensor_mul, tensor_trace, tensor_trace]
    congr 1
    unfold B
    have hv : v.valᴴ * v.val = 1 := Matrix.mem_unitaryGroup_iff'.mp v.property
    have hev : ((v⁻¹ * u).val) = v.valᴴ * u.val := rfl
    rw [hev, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = (v.val * (omitZero r * v.valᴴ * (u.val * omitZero r * u.valᴴ))).trace := by
        simp only [Matrix.mul_assoc]
      _ = ((omitZero r * v.valᴴ * (u.val * omitZero r * u.valᴴ)) * v.val).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have hinner (u : U (r+1)) : (meanTensor r n * piKron n (B u)).trace =
      ∫ v : U (r+1), (piKron n (omitZero r) * piKron n (B v)).trace ∂haar (r+1) := by
    rw [Matrix.trace_mul_comm, mean_trace_mul]
    have heq (v : U (r+1)) : (piKron n (B u) * piKron n (B v)).trace =
        (piKron n (omitZero r) * piKron n (B (u⁻¹ * v))).trace := hrot v u
    simp_rw [heq]
    let f : U (r+1) → ℂ := fun v => (piKron n (omitZero r) * piKron n (B v)).trace
    change ∫ v, f (u⁻¹ * v) ∂haar (r+1) = ∫ v, f v ∂haar (r+1)
    exact integral_mul_left_eq_self f _
  simp_rw [hinner]
  simp only [integral_const, probReal_univ, one_smul]
  simp_rw [tensor_mul, tensor_trace, B_trace_mul, ← Complex.ofReal_pow]
  rw [integral_complex_ofReal]

private theorem re_trace_star_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A C : Matrix ι ι ℂ) : (Aᴴ * C).trace.re =
      (∑ i : ι × ι, ((A i.1 i.2).re * (C i.1 i.2).re + (A i.1 i.2).im * (C i.1 i.2).im)) := by
  rw [Fintype.sum_prod_type_right]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]

private theorem trace_pair_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A C : Matrix ι ι ℂ) :
    ((Aᴴ*C).trace.re)^2 ≤ (Aᴴ*A).trace.re * (Cᴴ*C).trace.re := by
  simp only [re_trace_star_mul]
  let f (i : ι × ι ⊕ ι × ι) := Sum.elim (fun ij : ι × ι => (A ij.1 ij.2).re)
    (fun ij : ι × ι => (A ij.1 ij.2).im) i
  let g (i : ι × ι ⊕ ι × ι) := Sum.elim (fun ij : ι × ι => (C ij.1 ij.2).re)
    (fun ij : ι × ι => (C ij.1 ij.2).im) i
  simpa only [f, g, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib, pow_two] using
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι ⊕ ι × ι)) f g)


private def scalar (r : ℕ) : ℝ := ((r+1 : ℕ) : ℝ) / (r : ℝ)^2

/-- A uniform corank-one tensor mixture compared to the uniform full-rank state. -/
private theorem overlap_bound (r n : ℕ) (hr : 0 < r) (hn : 0 < n)
    (hreg : (n : ℝ)/(r : ℝ)^2 ≤ 1/2) :
    ((meanTensor r n * meanTensor r n).trace.re) * (scalar r)^n ≤
      1 + 2 * ((n : ℝ)/(r : ℝ)^2)^2 := by
  rw [mean_square, Complex.ofReal_re, ← integral_mul_const]
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hs : 0 ≤ scalar r := by unfold scalar; positivity
  let a : ℝ := 1 - ((r : ℝ)^2)⁻¹
  let q : U (r+1) → ℝ := fun u => Complex.normSq (col (Nat.succ_pos r) u 0)
  let s : ℝ := (n : ℝ)/(r : ℝ)^2
  have ha₀ : 0 ≤ a := by
    dsimp [a]
    have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast hr
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by nlinarith))
  have ha₁ : a ≤ 1 := sub_le_self _ (by positivity)
  have hs₀ : 0 ≤ s := by positivity
  have hq : Continuous q := by
    change Continuous (fun u : U (r+1) => Complex.normSq (u.val 0 0))
    exact Complex.continuous_normSq.comp (continuous_subtype_val.matrix_elem 0 0)
  have he : (fun u : U (r+1) => ((r : ℝ) - 1 + Complex.normSq (col (Nat.succ_pos r) u 0)) ^ n * scalar r ^ n) =
      fun u => (scalar r*q u+a)^n := by
    funext u
    rw [← mul_pow]
    congr 1
    change ((r : ℝ) - 1 + q u) * scalar r = _
    dsimp [a, scalar]
    push_cast
    field_simp
    ring
  rw [he]
  simp_rw [add_pow]
  rw [integral_finsetSum]
  · let m (k : ℕ) : ℝ := (k.factorial : ℝ) / ∏ j : Fin k, (((r+1 : ℕ) : ℝ) + j.val)
    have hterm (k : ℕ) :
        (∫ u : U (r+1), (scalar r*q u)^k * a^(n-k) * (n.choose k : ℝ) ∂haar (r+1)) =
        (scalar r)^k * m k * a^(n-k) * (n.choose k : ℝ) := by
      simp_rw [mul_pow]
      rw [integral_mul_const, integral_mul_const, integral_const_mul]
      have hmoment : (∫ u : U (r+1), q u^k ∂haar (r+1)) = m k := by
        simpa only [q, m, show (⟨0,Nat.succ_pos r⟩ : Fin (r+1)) = 0 from Fin.ext rfl] using
          coordMoment (d := r+1) (Nat.succ_pos r) k
      rw [hmoment]
    simp_rw [hterm]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n+1)) (fun k => k < 2)]
    have hidx : (Finset.range (n+1)).filter (fun k => k < 2) = {0,1} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hsmall : (∑ k ∈ ({0,1} : Finset ℕ), (scalar r)^k * m k * a^(n-k) * (n.choose k : ℝ)) ≤ 1 := by
      simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton,
        pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, pow_one,
        Nat.choose_one_right]
      have hm0 : m 0 = 1 := by simp [m]
      have hm1 : m 1 = 1 / (((r+1 : ℕ) : ℝ)) := by simp [m]
      have hx : scalar r * m 1 = ((r : ℝ)^2)⁻¹ := by
        rw [hm1]; unfold scalar; field_simp
      have hbase (k : ℕ) : a ^ k * (1 + (k : ℝ) * (1-a)) ≤ 1 := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, Nat.cast_succ]
          have hi : a * (1 + ((k : ℝ) + 1) * (1-a)) ≤ 1 + (k : ℝ)*(1-a) := by
            nlinarith [mul_nonneg (sq_nonneg (1-a)) (show 0 ≤ (k : ℝ) + 1 by positivity)]
          calc
            _ = a^k * (a * (1 + ((k : ℝ) + 1) * (1-a))) := by ring
            _ ≤ _ := (mul_le_mul_of_nonneg_left hi (by positivity)).trans ih
      rw [hm0, one_mul, hx]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [Nat.succ_sub_one, pow_succ, Nat.cast_succ]
      convert hbase k using 1
      dsimp [a]
      ring
    have htail : (∑ k ∈ (Finset.range (n+1)).filter (fun k => ¬ k < 2),
        (scalar r)^k * m k * a^(n-k) * (n.choose k : ℝ)) ≤ 2*s^2 := by
      have hratio (k : ℕ) : ((r+1 : ℕ) : ℝ)^k / (∏ j : Fin k, (((r+1 : ℕ) : ℝ) + j.val)) ≤ 1 := by
        apply (div_le_iff₀ (by positivity)).2
        rw [one_mul, ← show (∏ _j : Fin k, ((r+1 : ℕ) : ℝ)) = ((r+1 : ℕ) : ℝ)^k by simp]
        exact Finset.prod_le_prod (fun _ _ => by positivity) fun _ _ => le_add_of_nonneg_right (by positivity)
      calc
        _ ≤ ∑ k ∈ (Finset.range (n+1)).filter (fun k => ¬ k < 2), s^k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hdes := Nat.descFactorial_le_pow n k
          have hdes' : (k.factorial : ℝ) * (n.choose k : ℝ) ≤ (n : ℝ)^k := by
            exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n k ▸ hdes)
          have hpow : a^(n-k) ≤ 1 := pow_le_one₀ ha₀ ha₁
          unfold m scalar s
          rw [div_pow]
          calc
            _ = (((r : ℝ)^2)⁻¹^k * ((k.factorial : ℝ) * (n.choose k : ℝ))) * a^(n-k) *
                (((r+1 : ℕ) : ℝ)^k / ∏ j : Fin k, (((r+1 : ℕ) : ℝ) + j.val)) := by
              rw [inv_pow]
              ring
            _ ≤ ((r : ℝ)^2)⁻¹^k * (n : ℝ)^k * 1 * 1 := by
              gcongr
              exact hratio k
            _ = _ := by rw [mul_one, mul_one, div_eq_mul_inv, mul_pow, mul_comm]
        _ ≤ ∑' k : ℕ, s^2 * s^k := by
          let S := (Finset.range (n+1)).filter (fun k => ¬ k < 2)
          let h : ℕ → ℕ := fun k => k - 2
          have hS (k : ℕ) (hk : k ∈ S) : 2 ≤ k := Nat.le_of_not_gt (Finset.mem_filter.mp hk).2
          have hinj : Set.InjOn h ↑S := by
            intro x hx y hy heq
            have hx' := hS x hx
            have hy' := hS y hy
            dsimp [h] at heq
            omega
          rw [show (∑ k ∈ S, s^k) = ∑ k ∈ S.image h, s^2 * s^k by
            rw [Finset.sum_image hinj]
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [← pow_add, show 2 + h k = k by dsimp [h]; have := hS k hk; omega]]
          exact ((summable_geometric_of_lt_one hs₀ (by dsimp [s]; linarith)).mul_left _).sum_le_tsum _
            (fun _ _ => by positivity)
        _ = s^2 * (1-s)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hs₀ (by dsimp [s]; linarith)]
        _ ≤ _ := by
          rw [mul_comm 2]
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          rw [← one_div]
          exact (div_le_iff₀ (by dsimp [s]; linarith)).2 (by dsimp [s]; linarith)
    rw [hidx]
    exact add_le_add hsmall htail
  · intro k _
    exact int_cont ((((continuous_const.mul hq).pow _).mul continuous_const).mul continuous_const)


private theorem mean_adjoint (r n : ℕ) : (meanTensor r n)ᴴ = meanTensor r n := by
  ext i j
  simp only [Matrix.conjTranspose_apply, meanTensor, Matrix.of_apply]
  let f : U (r+1) → ℂ := fun u => piKron n (B u) j i
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE
  have hi : Integrable f (haar (r+1)) := int_cont ((continuous_tensor.comp continuous_B).matrix_elem j i)
  change L (∫ u, f u ∂haar (r+1)) = _
  rw [← L.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [] with u
  have h := congrArg (fun M : Op (r+1) n => M i j) (tensor_adjoint n (B u))
  rw [B_adjoint] at h
  exact h

private theorem mean_trace (r n : ℕ) : (meanTensor r n).trace = (r : ℂ)^n := by
  have he := mean_trace_mul (1 : Op (r+1) n)
  simp only [one_mul] at he
  rw [he]
  have hb (u : U (r+1)) : (B u).trace = (r : ℂ) := by
    unfold B
    have hu : u.valᴴ * u.val = 1 := Matrix.mem_unitaryGroup_iff'.mp u.property
    rw [Matrix.trace_mul_cycle, hu, one_mul]
    simp [omitZero, Matrix.trace, Fin.sum_univ_succ, Fin.succ_ne_zero]
  simp_rw [tensor_trace, hb]
  simp

private def density (r n : ℕ) : Op (r+1) n :=
  ((r : ℂ)^n)⁻¹ • meanTensor r n

private def scale (r n : ℕ) : ℝ := (((r+1 : ℕ) : ℝ)^n)⁻¹

private def centered (r n : ℕ) : Op (r+1) n := density r n - (↑(scale r n) : ℂ) • 1

private theorem centered_adjoint (r n : ℕ) : (centered r n)ᴴ = centered r n := by
  simp only [centered, density, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    mean_adjoint, Matrix.conjTranspose_one, star_inv₀, star_pow, star_natCast, Complex.star_def,
    Complex.conj_ofReal]

private theorem centered_trace_sq (r n : ℕ) (hr : 0 < r) :
    (centered r n * centered r n).trace.re / scale r n =
      (meanTensor r n * meanTensor r n).trace.re * (scalar r)^n - 1 := by
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have hp : ((r : ℝ)^n) ≠ 0 := pow_ne_zero _ hr'
  have hd : ((r+1 : ℕ) : ℝ)^n ≠ 0 := by positivity
  have hdim : ((Fintype.card (Word (r+1) n) : ℕ) : ℝ) = ((r+1 : ℕ) : ℝ)^n := by simp [Word]
  simp only [centered, density, sub_mul, mul_sub, smul_mul_smul_comm, one_mul, mul_one,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, mean_trace, Matrix.trace_one,
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re, hdim, scale, scalar, div_pow]
  rw [← pow_mul, Nat.mul_comm 2, pow_mul]
  field_simp
  ring

private theorem weight_trace (r n : ℕ) (Z : Partition (r+1) n) :
    (isotypicProjector Z * density r n).trace.re =
      sw ((↑(1 / (r : ℝ)) : ℂ) • omitZero r) Z := by
  rw [sw, effectProb, density, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mean_trace_mul]
  simp_rw [weight_of_rotation]
  simp only [integral_const, probReal_univ, one_smul]
  congr 1
  have hK : piKron n ((↑(1 / (r : ℝ)) : ℂ) • omitZero r) =
      (((r : ℂ)^n)⁻¹) • piKron n (omitZero r) := by
    ext x y
    simp [piKron, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  rw [hK, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

end UsualPlusHaar

namespace UsualPlusLikelihood

private theorem cell_abs {r : ℕ} {ω : ℝ} (shape : YoungDiagram) (hU : Usual r ω shape)
    (i j : ℕ) (hij : (i,j) ∈ shape) : |(j : ℝ) - i| ≤ 10 * r / ω := by
  have hr : j < shape.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hij
  have hc : i < shape.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hij
  have hj : (j : ℝ) ≤ shape.rowLen 0 := by
    exact_mod_cast hr.le.trans (shape.rowLen_anti 0 i (Nat.zero_le i))
  have hi : (i : ℝ) ≤ shape.colLen 0 := by
    exact_mod_cast hc.le.trans (shape.colLen_anti 0 j (Nat.zero_le j))
  exact abs_le.mpr ⟨by linarith [hU.2, show 0 ≤ (j : ℝ) by positivity],
    by linarith [hU.1, show 0 ≤ (i : ℝ) by positivity]⟩

private theorem cell_sum (shape : YoungDiagram) (f : ℕ × ℕ → ℝ) :
    ∑ ij ∈ shape.cells, f ij = ∑ i ∈ Finset.range (shape.colLen 0),
      ∑ j ∈ Finset.range (shape.rowLen i), f (i,j) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.range (shape.colLen 0))]
  · refine Finset.sum_congr rfl fun i _ => ?_
    change ∑ ij ∈ shape.row i, f ij = _
    rw [YoungDiagram.row_eq_prod, Finset.sum_product, Finset.sum_singleton]
  · intro ij hij
    rw [Finset.mem_range, ← YoungDiagram.mem_iff_lt_colLen]
    exact shape.up_left_mem le_rfl (Nat.zero_le _) hij

private theorem star_cells (shape : YoungDiagram) (k : ℕ) :
    starPower k shape = ∑ ij ∈ shape.cells,
      (((ij.2 : ℝ) - ij.1 + 1/2)^k - ((ij.2 : ℝ) - ij.1 - 1/2)^k) := by
  rw [cell_sum, starPower, starShift]
  refine Finset.sum_congr rfl fun i _ => ?_
  let f : ℕ → ℝ := fun j => ((j : ℝ) - i - 1/2)^k
  have htel (m : ℕ) : ∑ j ∈ Finset.range m, (f (j+1) - f j) = f m - f 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have h1 (j : ℕ) : ((j : ℝ) - i + 1/2)^k = f (j+1) := by
    unfold f
    push_cast
    congr 1
    ring
  have hn : ((shape.rowLen i : ℝ) - ((i : ℝ)+1) - (-1/2))^k = f (shape.rowLen i) := by
    unfold f
    congr 1
    ring
  have h0 : (-((i : ℝ)+1) - (-1/2))^k = f 0 := by
    unfold f
    push_cast
    congr 1
    ring
  simp only [h1, hn, h0]
  exact (htel _).symm

private theorem hasSum_log_tail {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ => if 2 ≤ k then (-x)^k / (k : ℝ) else 0) (x - Real.log (1+x)) := by
  let f : ℕ → ℝ := fun k => (-x)^(k+1) / ((k : ℝ)+1)
  let g : ℕ → ℝ := fun k => if 2 ≤ k then (-x)^k / (k : ℝ) else 0
  have hf : HasSum f (-Real.log (1+x)) := by
    simpa only [sub_neg_eq_add] using Real.hasSum_pow_div_log_of_abs_lt_one (x := -x) (by simpa using hx)
  have htail : ∀ k : ℕ, g (k+1) = if k = 0 then 0 else f k := by
    intro k
    cases k with
    | zero => simp [g]
    | succ k => simp [g, f]
  have href : ∀ k : ℕ, (if k = 0 then (0 : ℝ) else f k) = f k - (if k = 0 then f 0 else 0) := by
    intro k; by_cases hk : k = 0 <;> simp [hk]
  have hsingle : HasSum (fun k : ℕ => if k = 0 then f 0 else 0) (f 0) := by
    simpa only [eq_comm] using (hasSum_ite_eq (0 : ℕ) (f 0))
  have hsum : HasSum (fun k => g (k+1)) (-Real.log (1+x) - f 0) := by
    simp_rw [htail, href]
    exact hf.sub hsingle
  have hg0 : g 0 = 0 := by simp [g]
  have H := (hasSum_nat_add_iff (f := g) 1).mp hsum
  simpa [f, hg0, sub_eq_add_neg, add_comm] using H

private theorem log_formula {r : ℕ} {ω : ℝ} (hω : 200 ≤ ω) (hr : 0 < r) (shape : YoungDiagram)
    (hU : Usual r ω shape) :
    logInfinite r shape = ∑ ij ∈ shape.cells,
      ((1 : ℝ) / ((r : ℝ)+1/2) +
        (Real.log ((r : ℝ) + ((ij.2 : ℝ) - ij.1)) -
         Real.log ((r : ℝ) + 1 + ((ij.2 : ℝ) - ij.1)))) := by
  let a : ℝ := (r : ℝ) + 1/2
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have ha : 0 < a := by dsimp [a]; positivity
  let c : ℕ × ℕ → ℝ := fun ij => (ij.2 : ℝ) - ij.1
  let f (x : ℝ) (k : ℕ) := if 2 ≤ k then (-x)^k / (k : ℝ) else 0
  have hx (ij : ℕ × ℕ) (hij : ij ∈ shape.cells) : |(c ij + 1/2)/a| < 1 ∧ |(c ij - 1/2)/a| < 1 := by
    have hcell := cell_abs shape hU ij.1 ij.2 hij
    change |c ij| ≤ _ at hcell
    have hω' : 0 < ω := by linarith
    have hsmall : 10 * (r : ℝ) / ω ≤ (r : ℝ)/2 := by
      apply (div_le_iff₀ hω').2
      nlinarith [mul_nonneg hr'.le (show 0 ≤ ω - 20 by linarith)]
    simp only [abs_div, abs_of_pos ha, div_lt_one ha]
    constructor <;> apply abs_lt.mpr <;> rcases abs_le.mp (hcell.trans hsmall) with ⟨hl,hh⟩ <;>
      constructor <;> dsimp [a] <;> linarith
  have hterm (k : ℕ) :
      (if 2 ≤ k then (-1 : ℝ)^k * starPower k shape / ((k : ℝ)*a^k) else 0) =
        ∑ ij ∈ shape.cells, (f ((c ij+1/2)/a) k - f ((c ij-1/2)/a) k) := by
    by_cases hk : 2 ≤ k
    · simp only [f, if_pos hk, star_cells, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun ij _ => ?_
      change (-1 : ℝ)^k * ((c ij+1/2)^k - (c ij-1/2)^k) / ((k : ℝ)*a^k) =
        (-((c ij+1/2)/a))^k / (k : ℝ) - (-((c ij-1/2)/a))^k / (k : ℝ)
      have hneg (x : ℝ) : (-(x/a))^k = (-1 : ℝ)^k * x^k / a^k := by
        rw [← neg_div, div_pow, neg_eq_neg_one_mul x, mul_pow]
      rw [hneg, hneg]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · simp [hk, f]
  have htosum : HasSum (fun k : ℕ => ∑ ij ∈ shape.cells,
      (f ((c ij+1/2)/a) k - f ((c ij-1/2)/a) k))
      (∑ ij ∈ shape.cells, (((c ij+1/2)/a - Real.log (1+(c ij+1/2)/a)) -
        ((c ij-1/2)/a - Real.log (1+(c ij-1/2)/a)))) :=
    hasSum_sum fun ij hij => (hasSum_log_tail (hx ij hij).1).sub (hasSum_log_tail (hx ij hij).2)
  unfold logInfinite
  change (∑' k : ℕ, if 2 ≤ k then (-1 : ℝ)^k * starPower k shape / ((k : ℝ)*a^k) else 0) = _
  simp_rw [hterm]
  rw [htosum.tsum_eq]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hp₁ := (abs_lt.mp (hx ij hij).1).1
  have hp₂ := (abs_lt.mp (hx ij hij).2).1
  have he₁ : 1+(c ij+1/2)/a = ((r : ℝ)+1+c ij)/a := by dsimp [a]; field_simp; ring
  have he₂ : 1+(c ij-1/2)/a = ((r : ℝ)+c ij)/a := by dsimp [a]; field_simp; ring
  rw [he₁, he₂] 
  have hn₁ : 0 < (r : ℝ)+1+c ij := (div_pos_iff_of_pos_right ha).mp (he₁ ▸ (show 0 < 1+(c ij+1/2)/a by linarith))
  have hn₂ : 0 < (r : ℝ)+c ij := (div_pos_iff_of_pos_right ha).mp (he₂ ▸ (show 0 < 1+(c ij-1/2)/a by linarith))
  rw [Real.log_div hn₁.ne' ha.ne', Real.log_div hn₂.ne' ha.ne']
  change (c ij + 1/2)/a - _ - ((c ij - 1/2)/a - _) = 1/a + _
  ring

end UsualPlusLikelihood

namespace UsualPlusLikelihood

abbrev Word (d n : ℕ) := Fin n → Fin d

private theorem tensor_diag (d n : ℕ) (p : Fin d → ℂ) :
    piKron n (Matrix.diagonal p) = Matrix.diagonal (fun w : Word d n => ∏ i, p (w i)) := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp [piKron]
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ y i := by
      by_contra! hh
      exact h (funext hh)
    rw [Matrix.diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem uniform_mass_expr {d n : ℕ} (Y : Partition d n) :
    swSpectrum (unif d) Y = ((d : ℝ)^n)⁻¹ * (isotypicProjector Y).trace.re := by
  rw [swSpectrum, sw, effectProb]
  simp only [unif]
  rw [tensor_diag]
  have he : (Matrix.diagonal (fun w : Word d n => ∏ i : Fin n, (↑(1 / (d : ℝ)) : ℂ))) =
      ((↑(((d : ℝ)^n)⁻¹) : ℂ)) • (1 : Matrix (Word d n) (Word d n) ℂ) := by
    ext x y
    by_cases h : x = y <;> simp [h, one_div]
  rw [he, Matrix.mul_smul, mul_one, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

private theorem uniform_mass_nonneg {d n : ℕ} (Y : Partition d n) :
    0 ≤ swSpectrum (unif d) Y := by
  rw [uniform_mass_expr]
  refine mul_nonneg (by positivity) ?_
  have hy := KWSpectrum.Estimator.eq_2_4_projections Y
  have h : (isotypicProjector Y).PosSemidef := by
    simpa only [hy.2.1, hy.2.2.1] using Matrix.posSemidef_conjTranspose_mul_self (isotypicProjector Y)
  open scoped ComplexOrder in exact h.trace_nonneg.1

private theorem same_right_operator {d D n : ℕ} (Y : Partition d n) (Z : Partition D n)
    (h : Y.val = Z.val) : youngRightOperator Y = youngRightOperator Z := by
  obtain ⟨shape, hy⟩ := Y
  obtain ⟨shape', hz⟩ := Z
  change shape = shape' at h
  subst shape'
  rfl

private theorem isotypic_entry_same {n r : ℕ} (Y : Partition r n) (Z : Partition (r+1) n)
    (h : Y.val = Z.val) (x y : Word r n) :
    isotypicProjector Z (Fin.succ ∘ x) (Fin.succ ∘ y) = isotypicProjector Y x y := by
  have hs : spechtSpace Y = spechtSpace Z := by
    unfold spechtSpace
    rw [same_right_operator Y Z h]
  have hc (g : Equiv.Perm (Fin n)) : spechtCharacter Y g = spechtCharacter Z g := by
    unfold spechtCharacter spechtProjection
    have hs' (x : EuclideanSpace ℂ (Equiv.Perm (Fin n))) :
        (spechtSpace Y).starProjection x = (spechtSpace Z).starProjection x := by rw [hs]
    simp only [hs']
  have he (p : Equiv.Perm (Fin n)) :
      tensorPermutation (r+1) n p (Fin.succ ∘ x) (Fin.succ ∘ y) = tensorPermutation r n p x y := by
    have hf : (Fin.succ ∘ x = (Fin.succ ∘ y) ∘ p.symm) ↔ x = y ∘ p.symm := by
      constructor
      · intro hx
        exact funext fun i => Fin.succ_injective _ (congrFun hx i)
      · rintro rfl; rfl
    simp only [tensorPermutation, Matrix.of_apply, hf]
  have hdim : Module.finrank ℂ (spechtSpace Y) = Module.finrank ℂ (spechtSpace Z) :=
    congrArg (fun V : Submodule ℂ (EuclideanSpace ℂ (Equiv.Perm (Fin n))) => Module.finrank ℂ V) hs
  simp only [isotypicProjector, hdim, Matrix.smul_apply, Matrix.sum_apply, ← hc, he]

private def padded (r : ℕ) : Matrix (Fin (r+1)) (Fin (r+1)) ℂ :=
  Matrix.diagonal fun i => if i = 0 then (0 : ℂ) else (↑(1 / (r : ℝ)) : ℂ)

private theorem padded_mass {r n : ℕ} (Z : Partition (r+1) n) (Y : Partition r n)
    (h : Y.val = Z.val) : sw (padded r) Z = swSpectrum (unif r) Y := by
  classical
  rw [uniform_mass_expr, sw, effectProb, padded, tensor_diag, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum, Finset.mul_sum]
  let e : Word r n ↪ Word (r+1) n := ⟨(Fin.succ ∘ ·),
    fun _ _ h => funext fun i => Fin.succ_injective _ (congrFun h i)⟩
  have hc (x : Word (r+1) n) : x ∈ (Finset.univ : Finset (Word r n)).map e ↔ ∀ i, x i ≠ 0 := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨y, _, rfl⟩ i
      exact Fin.succ_ne_zero _
    · intro hx
      refine ⟨fun i => (x i).pred (hx i), Finset.mem_univ _, funext fun i => ?_⟩
      exact Fin.succ_pred (x i) (hx i)
  rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (Word r n)).map e))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    change (isotypicProjector Z (Fin.succ ∘ x) (Fin.succ ∘ x) *
      (∏ i : Fin n, if (Fin.succ (x i)) = 0 then (0 : ℂ) else _)).re = _
    rw [isotypic_entry_same Y Z h]
    simp [Fin.succ_ne_zero, Fintype.card_fin, ← Complex.ofReal_pow,
      -Complex.ofReal_inv, one_div, inv_pow, mul_comm]
  · intro x _ hx
    have hz : ∃ i, x i = 0 := by simpa only [hc, not_forall, not_not] using hx
    obtain ⟨i, hi⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero, Complex.zero_re]

private def hookFactor (shape : YoungDiagram) : ℝ :=
  ∏ c ∈ shape.cells, (MixedCloning.Optimal.hook shape c : ℝ)

private theorem eval_uniform_schur {d n : ℕ} (Y : Partition d n) :
    MvPolynomial.eval (unif d) (schurPolynomial Y) =
      ((d : ℝ)^n)⁻¹ * (MixedCloning.Optimal.schurCount Y.val d : ℝ) := by
  classical
  have hpred (T : Y.val.cells → Fin d) :
      IsSemistandardFilling Y T ↔ MixedCloning.Optimal.IsSSYT Y.val d T := by
    constructor
    · intro h
      constructor
      · intro a b hab hle
        rcases lt_or_eq_of_le hle with hab' | hab'
        · exact (h a b).1 hab hab'
        · have he : a = b := Subtype.ext (Prod.ext hab hab')
          simp [he]
      · exact fun a b => (h a b).2
    · intro h a b
      exact ⟨fun hab hl => h.1 a b hab hl.le, h.2 a b⟩
  have hsize : Y.val.cells.card = n := Y.property.1
  unfold schurPolynomial
  simp only [map_sum, map_prod, MvPolynomial.eval_X, unif, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe, hsize, one_div, inv_pow, Finset.sum_const,
    nsmul_eq_mul]
  rw [mul_comm]
  congr 1
  have hcard : ((Finset.univ : Finset (Y.val.cells → Fin d)).filter (IsSemistandardFilling Y)).card =
      MixedCloning.Optimal.schurCount Y.val d := by
    unfold MixedCloning.Optimal.schurCount
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    exact ⟨fun x => ⟨x.val, (hpred _).mp (Finset.mem_filter.mp x.property).2⟩,
      fun x => ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpred _).mpr x.property⟩⟩,
      fun x => rfl, fun x => rfl⟩
  exact_mod_cast hcard

private theorem sw_hook {d n : ℕ} (Y : Partition d n) :
    swSpectrum (unif d) Y = ((Module.finrank ℂ (spechtSpace Y) : ℝ) / hookFactor Y.val) *
      ∏ c ∈ Y.val.cells, ((d : ℝ) + ((c.2 : ℝ)-c.1)) / d := by
  have h17 := KWSpectrum.Estimator.eq_17 Y (Matrix.diagonal fun j => ((unif d j : ℝ) : ℂ))
  have h20 := KWSpectrum.Estimator.eq_20 Y 1 (by simp) (unif d)
  simp only [one_mul, star_one, mul_one] at h20
  rw [swSpectrum, sw, effectProb, Matrix.trace_mul_comm, h17, h20,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re, eval_uniform_schur]
  rw [(MixedCloning.Optimal.hook_content d Y.val Y.property.2).2]
  simp only [MixedCloning.Optimal.content, Int.cast_sub, Int.cast_natCast]
  have hsize : Y.val.cells.card = n := Y.property.1
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const, hsize, hookFactor]
  ring

private theorem usual_height {r : ℕ} {ω : ℝ} (hω : 200 ≤ ω) (shape : YoungDiagram)
    (hu : Usual r ω shape) : shape.colLen 0 ≤ r := by
  have hw : 0 < ω := by linarith
  have hb : 10 * (r : ℝ) / ω ≤ r := (div_le_iff₀ hw).2 (by
    nlinarith [mul_nonneg (show 0 ≤ (r : ℝ) by positivity) (show 0 ≤ ω-10 by linarith)])
  exact_mod_cast hu.2.trans hb

private theorem hook_ratio {r n : ℕ} {ω : ℝ} (hr : 0 < r) (hω : 200 ≤ ω)
    (Y : Partition r n) (Z : Partition (r+1) n) (hYZ : Y.val = Z.val) (hu : Usual r ω Z.val) :
    swSpectrum (unif r) Y = swSpectrum (unif (r+1)) Z *
      Real.exp (logInfinite r Z.val + (n : ℝ) * (Real.log (((r : ℝ)+1)/r) - 1/((r : ℝ)+1/2))) := by
  let c : ℕ × ℕ → ℝ := fun x => (x.2 : ℝ) - x.1
  let t : ℝ := (r : ℝ) + 1
  let b : ℝ := (r : ℝ) + 1/2
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have ht : 0 < t := by dsimp [t]; positivity
  let f (a : ℝ) (ij : ℕ × ℕ) := (a + c ij) / a
  have hp (ij : ℕ × ℕ) (hij : ij ∈ Z.val.cells) : 0 < (r : ℝ)+c ij := by
    have hc' := cell_abs Z.val hu ij.1 ij.2 hij
    change |c ij| ≤ 10 * r / ω at hc'
    have hsmall : 10 * (r : ℝ) / ω ≤ (r : ℝ)/2 :=
      (div_le_iff₀ (by linarith)).2 (by nlinarith [mul_nonneg hr'.le (show 0 ≤ ω-20 by linarith)])
    linarith [(abs_le.mp (hc'.trans hsmall)).1]
  have hf (ij : ℕ × ℕ) (hij : ij ∈ Z.val.cells) : 0 < f r ij ∧ 0 < f t ij := by
    exact ⟨div_pos (hp ij hij) hr', div_pos (by dsimp [t]; linarith [hp ij hij]) ht⟩
  have hdim : spechtSpace Y = spechtSpace Z := by
    unfold spechtSpace
    rw [same_right_operator Y Z hYZ]
  rw [sw_hook, sw_hook, hYZ, hdim]
  push_cast
  change _ * (∏ ij ∈ Z.val.cells, f r ij) = _ * (∏ ij ∈ Z.val.cells, f t ij) * _
  rw [mul_assoc]
  congr 1
  have hsize : (Z.val.cells.card : ℝ) = n := by exact_mod_cast Z.property.1
  have hh : logInfinite r Z.val + (n : ℝ) * (Real.log (t/r) - 1/b) =
      ∑ ij ∈ Z.val.cells, (Real.log (f r ij) - Real.log (f t ij)) := by
    rw [log_formula hω hr Z.val hu, ← hsize, ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij => ?_
    unfold f
    rw [Real.log_div (hp ij hij).ne' hr'.ne', Real.log_div (by dsimp [t]; linarith [hp ij hij] :
      0 < t + c ij).ne' ht.ne', Real.log_div ht.ne' hr'.ne']
    change 1/b + (Real.log ((r : ℝ)+c ij) - Real.log (t+c ij)) + _ = _
    ring
  rw [hh, Finset.sum_sub_distrib, Real.exp_sub, ← Real.log_prod (fun ij hij => (hf ij hij).1.ne'),
    ← Real.log_prod (fun ij hij => (hf ij hij).2.ne'), Real.exp_log (Finset.prod_pos fun ij hij => (hf ij hij).1),
    Real.exp_log (Finset.prod_pos fun ij hij => (hf ij hij).2), ← mul_div_assoc,
    mul_comm (∏ ij ∈ Z.val.cells, f t ij), mul_div_cancel_right₀ _
      (Finset.prod_pos fun ij hij => (hf ij hij).2).ne']

private theorem offset_bound (r n : ℕ) (hr : 0 < r) :
    |(n : ℝ) * (Real.log (((r : ℝ)+1)/r) - 1/((r : ℝ)+1/2))| ≤ (n : ℝ)/(r : ℝ)^2 := by
  have hp : 0 < (r : ℝ) := by positivity
  have hq : 0 < (r : ℝ)+1 := by positivity
  have ha : (r : ℝ) ≤ (r : ℝ)+1/2 := by linarith
  have hb : (r : ℝ)+1/2 ≤ (r : ℝ)+1 := by linarith
  have h1 := one_div_le_one_div_of_le hp ha
  have h2 := one_div_le_one_div_of_le (by positivity : 0 < (r : ℝ)+1/2) hb
  have hlo := Real.log_le_sub_one_of_pos (div_pos hp hq)
  have hhi := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hp.ne' hq.ne', ← neg_sub, ← Real.log_div hq.ne' hp.ne'] at hlo
  have hf : ((r : ℝ)+1)/r - 1 = 1/r := by field_simp; ring
  have hg : 1 - (r : ℝ)/((r : ℝ)+1) = 1/((r : ℝ)+1) := by field_simp; ring
  rw [hf] at hhi
  have hlo' : 1/((r : ℝ)+1) ≤ Real.log (((r : ℝ)+1)/r) := by linarith [hg]
  have hdel : 1/(r : ℝ) - 1/((r : ℝ)+1) ≤ 1/(r : ℝ)^2 := by
    calc
      _ = 1/((r : ℝ)*((r : ℝ)+1)) := by field_simp; ring
      _ ≤ _ := by gcongr; nlinarith
  rw [abs_mul, abs_of_nonneg (by positivity), show (n : ℝ)/(r : ℝ)^2 = (n : ℝ)*(1/(r : ℝ)^2) by ring]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)

end UsualPlusLikelihood


namespace UsualPlusLikelihood

open UsualPlusHaar
attribute [local instance] Classical.propDecidable

private theorem projection_square_bound {r n : ℕ} (Z : Partition (r+1) n) :
    let P := isotypicProjector Z
    let S := centered r n
    (((P*S).trace.re)^2 / swSpectrum (unif (r+1)) Z) ≤ (P*(S*S)).trace.re / scale r n := by
  let P := isotypicProjector Z
  let S := centered r n
  have h := KWSpectrum.Estimator.eq_2_4_projections Z
  have hpp : Pᴴ * P = P := by
    change (isotypicProjector Z)ᴴ * isotypicProjector Z = isotypicProjector Z
    rw [h.2.1, h.2.2.1]
  have ht : 0 ≤ P.trace.re := by
    have hps := Matrix.posSemidef_conjTranspose_mul_self P
    rw [hpp] at hps
    exact hps.trace_nonneg.1
  have hs : 0 < scale r n := by unfold scale; positivity
  have heq₁ : Pᴴ * (P*S) = P*S := by rw [← Matrix.mul_assoc, hpp]
  have heq₂ : (P*S)ᴴ * (P*S) = S*(P*S) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, heq₁]
    have hS : Sᴴ = S := centered_adjoint r n
    rw [hS]
  have heq₃ : (S*(P*S)).trace = (P*(S*S)).trace := by
    rw [Matrix.trace_mul_comm S, Matrix.mul_assoc]
  have hcs := trace_pair_bound P (P*S)
  rw [hpp, heq₁, heq₂, heq₃] at hcs
  change (P*S).trace.re ^ 2 / swSpectrum (unif (r+1)) Z ≤ (P*(S*S)).trace.re / scale r n
  rw [uniform_mass_expr]
  change (P*S).trace.re ^ 2 / (scale r n * P.trace.re) ≤ _
  by_cases he : P.trace.re = 0
  · rw [he, mul_zero, div_zero]
    apply div_nonneg _ hs.le
    have hp := Matrix.posSemidef_conjTranspose_mul_self (P*S)
    rw [heq₂] at hp
    simpa only [heq₃, Complex.zero_re] using hp.trace_nonneg.1
  · have ht' : 0 < P.trace.re := lt_of_le_of_ne ht (Ne.symm he)
    apply (div_le_div_iff₀ (mul_pos hs ht') hs).2
    nlinarith [mul_le_mul_of_nonneg_left hcs hs.le]

private theorem centered_weight (r n : ℕ) (Z : Partition (r+1) n) :
    (isotypicProjector Z * centered r n).trace.re =
      sw ((↑(1 / (r : ℝ)) : ℂ) • omitZero r) Z - swSpectrum (unif (r+1)) Z := by
  rw [centered, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, weight_trace,
    Matrix.mul_smul, mul_one, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    uniform_mass_expr, scale]

private theorem padded_omitZero (r : ℕ) : (↑(1 / (r : ℝ)) : ℂ) • omitZero r = padded r := by
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 0 <;> simp [omitZero, padded, hi]
  · simp [omitZero, padded, hij]

private theorem abs_log_implies_quad {x q t : ℝ} (hq : 0 ≤ q) (hx : x = q * Real.exp t)
    (ht : 1 ≤ |t|) :
    x ≤ 4 * ((x-q)^2 / q) ∧ q ≤ 4 * ((x-q)^2 / q) := by
  rcases hq.eq_or_lt with hq0 | hq'
  · simp [← hq0, hx]
  let z := Real.exp t
  have hz : 0 < z := Real.exp_pos _
  have htwo : 2 ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  have hsplit : z ≤ 1/2 ∨ 2 ≤ z := by
    rcases (le_abs.mp ht) with ht' | ht'
    · right
      exact htwo.trans (Real.exp_le_exp.mpr ht')
    · left
      have h₁ : z ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg] at h₁
      exact h₁.trans (by simpa using inv_anti₀ (by norm_num : 0 < (2 : ℝ)) htwo)
  have hqeq : (x-q)^2 / q = q*(z-1)^2 := by rw [hx]; change (q*z-q)^2/q = _; field_simp
  have hbounds : z ≤ 4*(z-1)^2 ∧ 1 ≤ 4*(z-1)^2 := by
    rcases hsplit with h | h
    · have hprod := mul_nonneg (show 0 ≤ 1/2-z by linarith) (show 0 ≤ 3/2-z by linarith)
      constructor <;> nlinarith
    · have hprod := mul_nonneg (show 0 ≤ z-2 by linarith) (show 0 ≤ z-1/2 by linarith)
      constructor <;> nlinarith
  rw [hqeq, hx]
  change q*z ≤ _ ∧ q ≤ _
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hbounds.1 hq],
    by nlinarith [mul_le_mul_of_nonneg_left hbounds.2 hq]⟩

private theorem unusual_log_bound (r n : ℕ) (ω : ℝ) (h : RankRegime r n ω) :
    event (n := n) (unif r) (fun shape => Usual r ω shape ∧ 2 < |logInfinite r shape|) ≤
        8 / ω^4 ∧
    event (n := n) (unif (r+1)) (fun shape => Usual r ω shape ∧ 2 < |logInfinite r shape|) ≤
        8 / ω^4 := by
  classical
  let Q (Z : Partition (r+1) n) : ℝ :=
    ((isotypicProjector Z * centered r n).trace.re)^2 / swSpectrum (unif (r+1)) Z
  have hQ (Z : Partition (r+1) n) : 0 ≤ Q Z := div_nonneg (sq_nonneg _) (uniform_mass_nonneg Z)
  have hnrel : (n : ℝ)/(r : ℝ)^2 = ω⁻¹^2 := by
    rw [h.2.2.2.2, inv_pow]
    field_simp [(Nat.cast_pos.mpr h.1 : 0 < (r : ℝ)).ne', show ω ≠ 0 by linarith [h.2.2.1]]
  have hsmall : (n : ℝ)/(r : ℝ)^2 ≤ 1/2 := by
    rw [hnrel, inv_pow]
    have hω : 200 ≤ ω := h.2.2.1
    rw [← one_div]
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith)
  have hsum : (∑ Z : Partition (r+1) n, Q Z) ≤ 2 / ω^4 := by
    have hproj (Z : Partition (r+1) n) := projection_square_bound Z
    let shape := YoungDiagram.ofRowLens [n] (List.sortedGE_iff_pairwise.mpr (List.pairwise_singleton _ _))
    have hcells : shape.cells = ({0} : Finset ℕ) ×ˢ Finset.range n := by
      ext ⟨i,j⟩
      change (i,j) ∈ YoungDiagram.ofRowLens [n] (List.sortedGE_iff_pairwise.mpr (List.pairwise_singleton _ _)) ↔ _
      rw [YoungDiagram.mem_ofRowLens]
      simp [and_comm, eq_comm]
    have hp : shape.card = n := by change shape.cells.card = n; rw [hcells]; simp
    have hh : shape.colLen 0 ≤ r+1 := by
      by_contra! hgt
      have hm := YoungDiagram.mem_iff_lt_colLen.mpr hgt
      change (r+1, 0) ∈ shape.cells at hm
      rw [hcells] at hm
      simp at hm
    let Z₀ : Partition (r+1) n := ⟨shape, hp, hh⟩
    have hcompl := (KWSpectrum.Estimator.eq_2_4_projections Z₀).2.2.2.2.1
    calc
      _ ≤ ∑ Z : Partition (r+1) n, (isotypicProjector Z * (centered r n * centered r n)).trace.re /
          scale r n := Finset.sum_le_sum fun Z _ => hproj Z
      _ = (centered r n * centered r n).trace.re / scale r n := by
        simp only [← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
          hcompl, one_mul]
      _ ≤ _ := by
        rw [centered_trace_sq r n h.1]
        exact sub_le_iff_le_add.mpr ((overlap_bound r n h.1 h.2.1 hsmall).trans_eq (by
          rw [hnrel, inv_pow, inv_pow, ← pow_mul]
          ring))
  let E (shape : YoungDiagram) := Usual r ω shape ∧ 2 < |logInfinite r shape|
  have hpoint (Y : Partition r n) (Z : Partition (r+1) n) (he : Y.val = Z.val) (hz : E Z.val) :
      swSpectrum (unif r) Y ≤ 4 * Q Z ∧ swSpectrum (unif (r+1)) Z ≤ 4 * Q Z := by
    have hform := hook_ratio h.1 h.2.2.1 Y Z he hz.1
    have hoff := (offset_bound r n h.1).trans (hsmall.trans (by norm_num : (1/2 : ℝ) ≤ 1))
    have habs := abs_sub_le (logInfinite r Z.val + (n : ℝ) *
      (Real.log (((r : ℝ)+1)/r) - 1/((r : ℝ)+1/2))) 0
        ((n : ℝ) * (Real.log (((r : ℝ)+1)/r) - 1/((r : ℝ)+1/2)))
    have hgt : 1 ≤ |logInfinite r Z.val + (n : ℝ) *
      (Real.log (((r : ℝ)+1)/r) - 1/((r : ℝ)+1/2))| := by
      simp only [add_sub_cancel_right, sub_zero, zero_sub, abs_neg] at habs
      have h2 := hz.2
      linarith
    have hbd := abs_log_implies_quad (uniform_mass_nonneg Z) hform hgt
    simpa only [Q, centered_weight, padded_omitZero, padded_mass Z Y he] using hbd
  have hfactor : ∑ Z : Partition (r+1) n, 4 * Q Z ≤ 8 / ω^4 := by
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by ring)
  have hE (d : ℕ) : event (n := n) (unif d) E =
      ∑ Z : Partition d n, if E Z.val then swSpectrum (unif d) Z else 0 := by
    unfold event expect
    simp only [mul_ite, mul_one, mul_zero]
  change event (n := n) (unif r) E ≤ _ ∧ event (n := n) (unif (r+1)) E ≤ _
  rw [hE, hE]
  refine ⟨?_, ?_⟩
  · let emb : Partition r n ↪ Partition (r+1) n :=
      ⟨fun Y => ⟨Y.val, Y.property.1, Y.property.2.trans (Nat.le_succ r)⟩,
        fun _ _ h => Subtype.ext (congrArg (fun Z : Partition (r+1) n => Z.val) h)⟩
    calc
      _ ≤ ∑ Y : Partition r n, 4 * Q (emb Y) := by
        refine Finset.sum_le_sum fun Y _ => ?_
        by_cases hY : E Y.val
        · rw [if_pos hY]
          exact (hpoint Y (emb Y) rfl hY).1
        · rw [if_neg hY]
          exact mul_nonneg (by norm_num) (hQ _)
      _ ≤ ∑ Z : Partition (r+1) n, 4 * Q Z := by
        rw [← Finset.sum_map (s := Finset.univ) (e := emb) (f := fun Z => 4 * Q Z)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun Z _ _ => mul_nonneg (by norm_num) (hQ Z))
      _ ≤ _ := hfactor
  · refine (Finset.sum_le_sum (g := fun Z => 4 * Q Z) fun Z _ => ?_).trans hfactor
    by_cases hZ : E Z.val
    · rw [if_pos hZ]
      let Y : Partition r n := ⟨Z.val, Z.property.1, usual_height h.2.2.1 _ hZ.1⟩
      exact (hpoint Y Z rfl hZ).2
    · rw [if_neg hZ]
      exact mul_nonneg (by norm_num) (hQ _)

end UsualPlusLikelihood

namespace UsualPlusLikelihood

attribute [local instance] Classical.propDecidable

private theorem event_le_add {d n : ℕ} (A B C : YoungDiagram → Prop)
    (h : ∀ shape, A shape → B shape ∨ C shape) :
    event (n := n) (unif d) A ≤ event (n := n) (unif d) B + event (n := n) (unif d) C := by
  unfold event expect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun Z _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (uniform_mass_nonneg Z)
  change (if A Z.val then (1 : ℝ) else 0) ≤ (if B Z.val then 1 else 0) + (if C Z.val then 1 else 0)
  by_cases hZ : A Z.val
  · rcases h _ hZ with hB | hC
    · simp only [if_pos hZ, if_pos hB, le_add_iff_nonneg_right]
      positivity
    · simp only [if_pos hZ, if_pos hC, le_add_iff_nonneg_left]
      positivity
  · rw [if_neg hZ]
    positivity

private theorem unusual_bound {r n : ℕ} {ω : ℝ} (h : RankRegime r n ω) (d : ℕ) (hd : r ≤ d) :
    event (n := n) (unif d) (fun shape => ¬ Usual r ω shape) ≤ 1/ω^4 := by
  let B : ℕ := ⌈10*(r : ℝ)/ω⌉₊
  have hω : 200 ≤ ω := h.2.2.1
  have hωpos : 0 < ω := by linarith
  have hr : 0 < (r : ℝ) := by exact_mod_cast h.1
  have hdpos : 0 < d := h.1.trans_le hd
  have hd' : (r : ℝ) ≤ d := by exact_mod_cast hd
  have hrω : ω^2 ≤ (r : ℝ) :=
    (pow_le_pow_left₀ hωpos.le h.2.2.2.1 2).trans_eq (Real.sq_sqrt hr.le)
  have hBω : 10 * ω ≤ (B : ℝ) := by
    refine (show 10 * ω ≤ 10 * (r : ℝ)/ω by
      apply (le_div_iff₀ hωpos).2
      nlinarith).trans (Nat.le_ceil _)
  have hBp' : 0 < (B : ℝ) := by linarith
  have hBp : 0 < B := by exact_mod_cast hBp'
  have hBd : (B : ℝ) ≤ d := by
    apply Nat.cast_le.mpr
    apply Nat.ceil_le.mpr
    exact (div_le_iff₀ hωpos).2 (by
      nlinarith [mul_nonneg hr.le (show 0 ≤ ω-10 by linarith),
        mul_le_mul_of_nonneg_right hd' hωpos.le])
  have hBsq : 100 * (n : ℝ) ≤ (B : ℝ)^2 := by
    have he : (10 * (r : ℝ)/ω)^2 = 100*(n : ℝ) := by rw [h.2.2.2.2, div_pow]; ring
    rw [← he]
    exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 2
  have hbase : (1 + (B : ℝ)/d) * Real.exp 2 * n / (B : ℝ)^2 ≤ 1/2 := by
    have hden : 0 < (d : ℝ) := by exact_mod_cast hdpos
    have hexp : Real.exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = 1+1 by norm_num, Real.exp_add, ← pow_two]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 2).trans (by norm_num : (3 : ℝ)^2 ≤ 9)
    have hwidth : 1 + (B : ℝ)/d ≤ 2 := by
      have := (div_le_iff₀ hden).2 (by simpa using hBd : (B : ℝ) ≤ 1*d)
      linarith
    have hfac : (1 + (B : ℝ)/d) * Real.exp 2 * n ≤ 18 * n := by
      calc
        _ ≤ 2*9*(n : ℝ) := by gcongr
        _ = _ := by ring
    apply (div_le_iff₀ (sq_pos_of_pos hBp')).2
    nlinarith
  have hsplit := event_le_add (n := n) (d := d) (fun shape => ¬ Usual r ω shape)
    (fun shape => B ≤ shape.rowLen 0) (fun shape => B ≤ shape.colLen 0) (by
      intro shape hv
      simp only [Usual, not_and_or, not_le] at hv
      exact hv.imp (fun hh => Nat.ceil_le.mpr hh.le) (fun hh => Nat.ceil_le.mpr hh.le))
  have htail := schur_width_height_tails d n B hdpos hBp
  have hpow : ((1 + (B : ℝ)/d) * Real.exp 2 * n / (B : ℝ)^2)^B ≤ (1/2 : ℝ)^B :=
    pow_le_pow_left₀ (by positivity) hbase B
  have hlast : 2 * (1/2 : ℝ)^B ≤ 1/ω^4 := by
    rw [show (1/2 : ℝ)^B = (2 : ℝ)^(- (B : ℝ)) by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]]
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog' : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogω : Real.log ω ≤ ω := by linarith [Real.log_le_sub_one_of_pos hωpos]
    have hnet : Real.log 2 - Real.log 2 * (B : ℝ) ≤ -4 * Real.log ω := by
      nlinarith [mul_le_mul_of_nonneg_left hBω hlog,
        mul_nonneg (show 0 ≤ Real.log 2 - 1/2 by linarith) (show 0 ≤ 10*ω-1 by linarith)]
    have hexp2 : 2 * (2 : ℝ)^(- (B : ℝ)) = Real.exp (Real.log 2 - Real.log 2 * (B : ℝ)) := by
      rw [sub_eq_add_neg, show -(Real.log 2 * (B : ℝ)) = Real.log 2 * (-(B : ℝ)) by ring,
        Real.exp_add, Real.exp_mul, Real.exp_log (by norm_num)]
    rw [hexp2]
    have hexp : (1 : ℝ)/ω^4 = Real.exp (-4 * Real.log ω) := by
      rw [show -4 * Real.log ω = -(4 * Real.log ω) by ring, Real.exp_neg, mul_comm (4 : ℝ), Real.exp_mul,
        Real.exp_log hωpos, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    rw [hexp, Real.exp_le_exp]
    exact hnet
  exact hsplit.trans ((add_le_add (htail.1.trans hpow) (htail.2.trans hpow)).trans
    ((two_mul _).symm.le.trans hlast))

private theorem constant_absorbs (r n : ℕ) (ω : ℝ) (h : RankRegime r n ω) :
    9 / ω^4 ≤ Real.exp (9 * Real.rpow (truncation r ω) (201/100 : ℝ))/ω^4 := by
  have hω : 200 ≤ ω := h.2.2.1
  have hr : 0 < (r : ℝ) := by exact_mod_cast h.1
  have hc : 0 < truncation r ω := by
    unfold truncation
    have htop : 0 < Real.log (10*r) := Real.log_pos (by
      linarith [show 1 ≤ (r : ℝ) by exact_mod_cast h.1])
    have hbot : 0 < Real.log (ω/10) := Real.log_pos (by linarith)
    have hp : 0 < 3 * Real.log (10*r) / Real.log (ω/10) := by positivity
    exact Nat.ceil_pos.mpr hp
  have hpow : 1 ≤ Real.rpow (truncation r ω) (201/100 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hc) (by norm_num)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hp := Real.add_one_le_exp (9 * Real.rpow (truncation r ω) (201/100 : ℝ))
  nlinarith

end UsualPlusLikelihood

open UsualPlusLikelihood in
theorem solution : ∃ b : ℝ, 0 < b ∧ ∀ r n : ℕ, ∀ omega : ℝ,
    RankRegime r n omega →
      event (n := n) (unif r) (fun lambda => ¬ UsualPlus r omega lambda) ≤
        Real.exp (b*Real.rpow (truncation r omega) (201/100 : ℝ))/omega^4 ∧
      event (n := n) (unif (r+1)) (fun lambda => ¬ UsualPlus r omega lambda) ≤
        Real.exp (b*Real.rpow (truncation r omega) (201/100 : ℝ))/omega^4 := by
  refine ⟨9, by norm_num, ?_⟩
  intro r n ω h
  have hlog := unusual_log_bound r n ω h
  have htail (d : ℕ) (hd : r ≤ d) (hl : event (n := n) (unif d)
      (fun shape => Usual r ω shape ∧ 2 < |logInfinite r shape|) ≤ 8 / ω^4) :
      event (n := n) (unif d) (fun shape => ¬ UsualPlus r ω shape) ≤ 9 / ω^4 := by
    refine (event_le_add (fun shape => ¬ UsualPlus r ω shape) (fun shape => ¬ Usual r ω shape)
      (fun shape => Usual r ω shape ∧ 2 < |logInfinite r shape|) ?_).trans ?_
    · intro shape hv
      by_cases hu : Usual r ω shape
      · exact Or.inr ⟨hu, lt_of_not_ge fun hl => hv ⟨hu, hl⟩⟩
      · exact Or.inl hu
    · exact (add_le_add (unusual_bound h d hd) hl).trans_eq (by ring)
  exact ⟨(htail r le_rfl hlog.1).trans (constant_absorbs r n ω h),
    (htail (r+1) (Nat.le_succ _) hlog.2).trans (constant_absorbs r n ω h)⟩
