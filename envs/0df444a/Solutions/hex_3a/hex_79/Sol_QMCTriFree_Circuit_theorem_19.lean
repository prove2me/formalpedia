-- Prove2me | solution 1 for QMCTriFree.Circuit.theorem_19
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T14:39:20.516916+00:00
-- url     : https://prove2.me/submissions/e3abf513-1379-447c-b49e-41715462f91c

import Mathlib
import Definitions.hex_09.hex_21.Def_QMCTriFree_Circuit_Algorithm
import Theorems.hex_66.hex_06.Thm_QMCTriFree_Circuit_lemma_7
import Theorems.hex_05.hex_89.Thm_QMCTriFree_Circuit_corollary_8
import Theorems.hex_2a.hex_da.Thm_QMCProduct_HalfApprox_lemma_4
import Theorems.hex_a3.hex_18.Thm_QMCTriFree_Circuit_theorem_6
import Theorems.hex_f7.hex_66.Thm_QMCTriFree_Circuit_lemma_13
import Theorems.hex_e3.hex_57.Thm_QMCTriFree_Circuit_lemma_18
noncomputable section
open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix
namespace QTriBounds
/- The two-site Pauli inequalities are adapted from kmehltretter82's Prove2Me
submission cb0e8ed9-86be-46e8-bddc-ee1478948961 for Lemma 7, Apache-2.0. -/
private lemma pauli1_herm (a : Fin 4) : (pauli1 a).IsHermitian := by
  fin_cases a <;> ext i j <;> cases i <;> cases j <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ]

private lemma pauli1_sq (a : Fin 4) : pauli1 a * pauli1 a = 1 := by
  fin_cases a <;> ext i j <;> cases i <;> cases j <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply]

private lemma pauliOp_herm {n : ℕ} (s : PauliString n) : (pauliOp s).IsHermitian := by
  ext x y
  simp only [pauliOp, QAlgorithms.kronAll, Matrix.conjTranspose_apply, Matrix.of_apply,
    Complex.star_def, map_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  have h := congr_fun (congr_fun (pauli1_herm (s q)) (x q)) (y q)
  simpa [Matrix.conjTranspose_apply] using h

private lemma kronAll_mul {n : ℕ} (f g : Fin n → Matrix Bool Bool ℂ) :
    QAlgorithms.kronAll f * QAlgorithms.kronAll g = QAlgorithms.kronAll (fun q => f q * g q) := by
  ext x z
  simp only [QAlgorithms.kronAll, Matrix.mul_apply, Matrix.of_apply]
  have hterm : ∀ y : QAlgorithms.Qubits n,
      (∏ q : Fin n, f q (x q) (y q)) * (∏ q : Fin n, g q (y q) (z q)) =
      ∏ q : Fin n, (f q (x q) (y q) * g q (y q) (z q)) :=
    fun y => (Finset.prod_mul_distrib).symm
  simp_rw [hterm]
  symm
  exact Fintype.prod_sum fun q b => f q (x q) b * g q b (z q)

private lemma pauliOp_mul {n : ℕ} (s t : PauliString n) :
    pauliOp s * pauliOp t = QAlgorithms.kronAll (fun q => pauli1 (s q) * pauli1 (t q)) := by
  unfold pauliOp
  exact kronAll_mul _ _

private lemma idStr_deg {n : ℕ} : pauliDegree (idStr n) ≤ 2 := by
  simp [pauliDegree, idStr]

private lemma pairStr_deg {n : ℕ} (a : Fin 4) (i j : Fin n) : pauliDegree (pairStr a i j) ≤ 2 := by
  unfold pauliDegree pairStr
  have hsub : (Finset.univ.filter fun t : Fin n => (if t = i ∨ t = j then a else 0) ≠ 0) ⊆
      ({i, j} : Finset (Fin n)) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push Not at h
    simp [h.1, h.2] at ht
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

private def idP2 (n : ℕ) : P2 n := ⟨idStr n, idStr_deg⟩
private def pairP2 {n : ℕ} (a : Fin 4) (i j : Fin n) : P2 n := ⟨pairStr a i j, pairStr_deg a i j⟩

private lemma entry_id_pair {n : ℕ} (M : Matrix (P2 n) (P2 n) ℝ) (a : Fin 4) (i j : Fin n) :
    entry M (idStr n) (pairStr a i j) = M (idP2 n) (pairP2 a i j) := by
  simp [entry, idP2, pairP2, idStr_deg, pairStr_deg]

private lemma pauliOp_id {n : ℕ} : pauliOp (idStr n) = 1 := by
  ext x y
  simp only [pauliOp, idStr, QAlgorithms.kronAll, Matrix.of_apply, pauli1, ↓reduceIte,
    Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp only [if_neg h]
    obtain ⟨q, hq⟩ : ∃ q : Fin n, x q ≠ y q := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq)

private lemma pauli1_offdiag_mul (a b c : Fin 4)
    (h : (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 3) ∨
         (a = 2 ∧ b = 3 ∧ c = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1) ∨
         (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 3 ∧ c = 2)) :
    ∃ s : ℂ, (s = Complex.I ∨ s = -Complex.I) ∧ pauli1 a * pauli1 b = s • pauli1 c := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨Complex.I, Or.inl rfl, ?_⟩
    ext x y; cases x <;> cases y <;> simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply]
  · refine ⟨-Complex.I, Or.inr rfl, ?_⟩
    ext x y; cases x <;> cases y <;> simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply]
  · refine ⟨Complex.I, Or.inl rfl, ?_⟩
    ext x y; cases x <;> cases y <;> simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply]
  · refine ⟨-Complex.I, Or.inr rfl, ?_⟩
    ext x y; cases x <;> cases y <;> simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply]
  · refine ⟨Complex.I, Or.inl rfl, ?_⟩
    ext x y; cases x <;> cases y <;> simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply]
  · refine ⟨-Complex.I, Or.inr rfl, ?_⟩
    ext x y; cases x <;> cases y <;> simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply]

private lemma pauliOp_pair_mul_diff_same_edge {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (a b c : Fin 4)
    (h : (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 3) ∨
         (a = 2 ∧ b = 3 ∧ c = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1) ∨
         (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 3 ∧ c = 2)) :
    (pauliOp (pairStr a i j))ᴴ * pauliOp (pairStr b i j) =
      -((pauliOp (idStr n))ᴴ * pauliOp (pairStr c i j)) := by
  obtain ⟨s, hs, hmul⟩ := pauli1_offdiag_mul a b c h
  rw [(pauliOp_herm _).eq, (pauliOp_herm _).eq, pauliOp_id, one_mul, pauliOp_mul]
  ext x z
  simp only [QAlgorithms.kronAll, pauliOp, Matrix.of_apply, Matrix.neg_apply]
  have hterm : ∀ q : Fin n,
      (pauli1 (pairStr a i j q) * pauli1 (pairStr b i j q)) (x q) (z q) =
      (if q = i ∨ q = j then s else 1) * pauli1 (pairStr c i j q) (x q) (z q) := by
    intro q
    simp only [pairStr]
    by_cases hq : q = i ∨ q = j
    · simp [hq, hmul]
    · simp [hq, pauli1]
  simp_rw [hterm, Finset.prod_mul_distrib]
  have hprod : (∏ q : Fin n, if q = i ∨ q = j then s else 1) = -1 := by
    have hfilt : (Finset.univ.filter fun q : Fin n => q = i ∨ q = j) = {i, j} := by
      ext q; simp
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, hfilt, Finset.prod_pair hij]
    rcases hs with rfl | rfl <;> simp
  rw [hprod, neg_one_mul]

private lemma sum_pair_le_one {n : ℕ} (M : Matrix (P2 n) (P2 n) ℝ) (hM : IsFeasible M)
    {j k : Fin n} (hjk : j ≠ k) :
    M (idP2 n) (pairP2 1 j k) + M (idP2 n) (pairP2 2 j k) + M (idP2 n) (pairP2 3 j k) ≤ 1 := by
  let u : P2 n → ℝ := fun A =>
    (if A = idP2 n then 1 else 0) -
    (if A = pairP2 1 j k then 1 else 0) -
    (if A = pairP2 2 j k then 1 else 0) -
    (if A = pairP2 3 j k then 1 else 0)
  let u_fs : P2 n →₀ ℝ := Finsupp.onFinset Finset.univ u (fun _ _ => Finset.mem_univ _)
  have hnn : 0 ≤ star u ⬝ᵥ (M *ᵥ u) := by
    have h := hM.1.2 u_fs
    simpa [u_fs, Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h
  have h12 : pairP2 1 j k ≠ pairP2 2 j k := by
    intro h; have := congr_fun (congrArg Subtype.val h) j; simp [pairP2, pairStr] at this
  have h13 : pairP2 1 j k ≠ pairP2 3 j k := by
    intro h; have := congr_fun (congrArg Subtype.val h) j; simp [pairP2, pairStr] at this
  have h23 : pairP2 2 j k ≠ pairP2 3 j k := by
    intro h; have := congr_fun (congrArg Subtype.val h) j; simp [pairP2, pairStr] at this
  have h01 : idP2 n ≠ pairP2 1 j k := by
    intro h; have := congr_fun (congrArg Subtype.val h) j; simp [idP2, pairP2, idStr, pairStr] at this
  have h02 : idP2 n ≠ pairP2 2 j k := by
    intro h; have := congr_fun (congrArg Subtype.val h) j; simp [idP2, pairP2, idStr, pairStr] at this
  have h03 : idP2 n ≠ pairP2 3 j k := by
    intro h; have := congr_fun (congrArg Subtype.val h) j; simp [idP2, pairP2, idStr, pairStr] at this
  have hsym : ∀ A B : P2 n, M A B = M B A := fun A B => by
    have := congr_fun (congr_fun hM.1.1.eq B) A
    simpa [Matrix.conjTranspose_apply] using this
  have hdiag : ∀ A : P2 n, M A A = 1 := hM.2.2.2.2
  have hoff : ∀ a b c : Fin 4,
      ((a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 3) ∨
       (a = 2 ∧ b = 3 ∧ c = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1) ∨
       (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 3 ∧ c = 2)) →
      M (pairP2 a j k) (pairP2 b j k) = -M (idP2 n) (pairP2 c j k) :=
    fun a b c h => hM.2.2.1 _ _ _ _ (pauliOp_pair_mul_diff_same_edge hjk a b c h)
  have hexp : star u ⬝ᵥ (M *ᵥ u) =
      4 - 4 * (M (idP2 n) (pairP2 1 j k) + M (idP2 n) (pairP2 2 j k) + M (idP2 n) (pairP2 3 j k)) := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, u]
    have hS : ∀ f : P2 n → ℝ,
        (∑ A : P2 n, ((if A = idP2 n then 1 else 0) - (if A = pairP2 1 j k then 1 else 0) -
          (if A = pairP2 2 j k then 1 else 0) - (if A = pairP2 3 j k then 1 else 0)) * f A) =
        f (idP2 n) - f (pairP2 1 j k) - f (pairP2 2 j k) - f (pairP2 3 j k) := by
      intro f
      simp only [sub_mul, one_mul, zero_mul, ite_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have hS' : ∀ f : P2 n → ℝ,
        (∑ A : P2 n, f A * ((if A = idP2 n then 1 else 0) - (if A = pairP2 1 j k then 1 else 0) -
          (if A = pairP2 2 j k then 1 else 0) - (if A = pairP2 3 j k then 1 else 0))) =
        f (idP2 n) - f (pairP2 1 j k) - f (pairP2 2 j k) - f (pairP2 3 j k) := by
      intro f
      simp_rw [mul_comm (f _)]
      exact hS f
    rw [hS]
    simp_rw [hS', hdiag]
    rw [hsym (pairP2 1 j k) (idP2 n), hsym (pairP2 2 j k) (idP2 n),
      hsym (pairP2 3 j k) (idP2 n),
      hoff 1 2 3 (Or.inl ⟨rfl, rfl, rfl⟩),
      hoff 2 1 3 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
      hoff 2 3 1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))),
      hoff 3 2 1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))),
      hoff 3 1 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))),
      hoff 1 3 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))))]
    ring
  linarith


variable {n : ℕ} {M : Matrix (P2 n) (P2 n) ℝ} {w : Fin n → Fin n → ℝ}
  {β : ℝ} {i j : Fin n}

lemma x_bounds (hM : IsFeasible M) (hij : i ≠ j) (hwij : w i j ≠ 0) :
    xval M i j ∈ Set.Icc (-1:ℝ) 1 := by
  constructor
  · rw [xval, entry_id_pair, entry_id_pair, entry_id_pair]
    linarith [sum_pair_le_one M hM hij]
  have hh := lemma_7 w M hM i {j} (by simp [nbrs, hij.symm, hwij])
  simpa using hh

end QTriBounds

open MeasureTheory ProbabilityTheory
namespace GP

lemma eval_laws {n : ℕ} {A Ω : Type} [MeasurableSpace A] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure A} [IsProbabilityMeasure μ]
    {f : Ω → (Fin n → A)} (hf : MeasurePreserving f P (Measure.pi (fun _ => μ))) :
    iIndepFun (fun i ω => f ω i) P := by
  have he (i : Fin n) := (measurePreserving_eval (fun _ : Fin n => μ) i).comp hf
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (he i).measurable.aemeasurable)).mpr
  exact hf.map_eq.trans (congrArg Measure.pi (funext fun i => (he i).map_eq.symm))

abbrev Z (d : ℕ) := Fin 3 → Fin 3 → Fin d → ℝ
def R {d : ℕ} (a : Fin 3) (b : Fin (3*d)) (z : Z d) :=
  z a (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2

variable {d : ℕ}
lemma R_gauss (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    let P := Measure.pi (fun _ : Fin 3 => Measure.pi (fun _ : Fin 3 =>
      Measure.pi (fun _ : Fin d => μ)))
    let G := fun z : Fin (3 * (3 * d)) => R (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2
    (∀ i, Measurable (G i)) ∧ iIndepFun G P ∧ ∀ i, Measure.map (G i) P = μ := by
  intro P G
  let ν := Measure.pi (fun _ : Fin d => μ)
  let ν' := Measure.pi (fun _ : Fin 3 => ν)
  have h1 (a : Fin 3) : MeasurePreserving (fun z : Z d => z a) P ν' :=
    measurePreserving_eval (fun _ : Fin 3 => ν') a
  have h2 (a b : Fin 3) : MeasurePreserving (fun z : Z d => z a b) P ν :=
    (measurePreserving_eval (fun _ : Fin 3 => ν) b).comp (h1 a)
  have h3 (a b : Fin 3) (c : Fin d) : MeasurePreserving (fun z : Z d => z a b c) P μ :=
    (measurePreserving_eval (fun _ : Fin d => μ) c).comp (h2 a b)
  have hG (i) : MeasurePreserving (G i) P μ := h3 _ _ _
  refine ⟨fun i => (hG i).measurable, ?_, fun i => (hG i).map_eq⟩
  have h12 := iIndepFun_uncurry' (X := fun a b (z : Z d) => z a b) (fun a b => (h2 a b).measurable)
    (eval_laws (MeasurePreserving.id P)) (fun a => eval_laws (h1 a))
  have h123 := iIndepFun_uncurry' (X := fun (p : Fin 3 × Fin 3) c (z : Z d) => z p.1 p.2 c)
    (fun p c => (h3 p.1 p.2 c).measurable) h12 (fun p => eval_laws (h2 p.1 p.2))
  let e : Fin (3 * (3 * d)) ≃ (Fin 3 × Fin 3) × Fin d := finProdFinEquiv.symm.trans
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm).trans (Equiv.prodAssoc _ _ _).symm)
  exact iIndepFun.precomp e.injective h123

lemma Fcoef :
    (2 / (3:ℝ)) * (Real.Gamma (((3:ℝ)+1)/2) / Real.Gamma ((3:ℝ)/2)) ^ 2 =
    8 / (3 * Real.pi) := by
  rw [show ((3:ℝ)+1)/2 = 1+1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
    show (3:ℝ)/2 = 1/2 + 1 by norm_num, Real.Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),
    Real.Gamma_one_half_eq, div_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
  ring

end GP


set_option autoImplicit false
open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory
namespace GP
/- Pauli string algebra adapted from the Prove2Me submissions by shivm
(3af6021b-be92-4f4a-b2fa-dbbb2a9111c0) and kmehltretter82
(cb0e8ed9-86be-46e8-bddc-ee1478948961), licensed under Apache-2.0. -/
theorem pauli1_zero : pauli1 0 = 1 := by
  simp [pauli1]

theorem pauli1_herm (a : Fin 4) : (pauli1 a)ᴴ = pauli1 a := by
  fin_cases a <;> ext i j <;> cases i <;> cases j <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.conjTranspose_apply]

theorem kA_mul {n : ℕ} (A B : Fin n → Matrix Bool Bool ℂ) :
    QAlgorithms.kronAll A * QAlgorithms.kronAll B = QAlgorithms.kronAll (fun q => A q * B q) := by
  ext y z
  simp only [QAlgorithms.kronAll, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.prod_mul_distrib]

theorem kA_ct {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    (QAlgorithms.kronAll A)ᴴ = QAlgorithms.kronAll (fun q => (A q)ᴴ) := by
  ext y z
  simp only [QAlgorithms.kronAll, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

theorem kA_one {n : ℕ} :
    QAlgorithms.kronAll (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext y z
  simp [QAlgorithms.kronAll, Matrix.one_apply, Finset.prod_boole, funext_iff]

theorem pauliOp_herm {n : ℕ} (s : PauliString n) : (pauliOp s)ᴴ = pauliOp s := by
  unfold pauliOp
  rw [kA_ct]
  congr 1
  funext q
  exact pauli1_herm _

theorem deg_site {n : ℕ} (a : Fin 4) (i : Fin n) : pauliDegree (siteStr a i) ≤ 2 := by
  unfold pauliDegree
  have hsub : Finset.univ.filter (fun t => siteStr a i t ≠ 0) ⊆ {i} := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rw [Finset.mem_singleton]
    by_contra h
    apply ht.2
    simp [siteStr, h]
  calc (Finset.univ.filter (fun t => siteStr a i t ≠ 0)).card ≤ ({i} : Finset (Fin n)).card :=
        Finset.card_le_card hsub
    _ ≤ 2 := by simp

theorem site_prod {n : ℕ} (a : Fin 4) (i j : Fin n) (hij : i ≠ j) :
    (pauliOp (siteStr a i))ᴴ * pauliOp (siteStr a j) = pauliOp (pairStr a i j) := by
  rw [pauliOp_herm]
  unfold pauliOp
  rw [kA_mul]
  congr 1
  funext q
  simp only [siteStr, pairStr]
  by_cases hqi : q = i
  · have hqj : q ≠ j := fun h => hij (hqi.symm.trans h)
    rw [if_pos hqi, if_neg hqj, if_pos (Or.inl hqi), pauli1_zero, mul_one]
  · by_cases hqj : q = j
    · rw [if_neg hqi, if_pos hqj, if_pos (Or.inr hqj), pauli1_zero, one_mul]
    · rw [if_neg hqi, if_neg hqj, if_neg (fun h : q = i ∨ q = j => h.elim hqi hqj), pauli1_zero,
        mul_one]
private lemma idStr_deg {n : ℕ} : pauliDegree (idStr n) ≤ 2 := by
  simp [pauliDegree, idStr]

private lemma pairStr_deg {n : ℕ} (a : Fin 4) (i j : Fin n) : pauliDegree (pairStr a i j) ≤ 2 := by
  unfold pauliDegree pairStr
  have hsub : (Finset.univ.filter fun t : Fin n => (if t = i ∨ t = j then a else 0) ≠ 0) ⊆
      ({i, j} : Finset (Fin n)) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push Not at h
    simp [h.1, h.2] at ht
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)


variable {n d : ℕ} {M : Matrix (P2 n) (P2 n) ℝ}
    {W : Fin n → Fin 3 → Fin d → ℝ}

lemma entry_site (hM : IsFeasible M) (a : Fin 4) (i j : Fin n) (hij : i ≠ j) :
    entry M (siteStr a i) (siteStr a j) = entry M (idStr n) (pairStr a i j) := by
  simp only [entry, deg_site, pairStr_deg, idStr_deg, ↓reduceDIte]
  apply hM.2.1
  have he : pauliOp (idStr n) = 1 := by simp [pauliOp, idStr, pauli1_zero, kA_one]
  exact (site_prod a i j hij).trans (by simp [he])

lemma entry_diag (hM : IsFeasible M) (a : Fin 4) (i : Fin n) :
    entry M (siteStr a i) (siteStr a i) = 1 := by
  simp only [entry, deg_site, ↓reduceDIte]
  exact hM.2.2.2.2 _

def raw (W : Fin n → Fin 3 → Fin d → ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin (3*d)) :=
  WithLp.toLp 2 (fun b => W i (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2)

lemma raw_inner (hW : IsGramOfBlock M W) (i j : Fin n) :
    inner ℝ (raw W i) (raw W j) =
      ∑ σ : Fin 3, entry M (siteStr σ.succ i) (siteStr σ.succ j) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    ← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := d)), Fintype.sum_prod_type]
  simp only [raw, Pi.star_apply, star_trivial, WithLp.ofLp_toLp, Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro σ _
  simpa only [mul_comm] using hW i j σ σ

lemma raw_norm (hM : IsFeasible M) (hW : IsGramOfBlock M W) (i : Fin n) :
    ‖raw W i‖ = Real.sqrt 3 := by
  have hh := raw_inner hW i i
  rw [real_inner_self_eq_norm_sq] at hh
  simp [entry_diag hM] at hh
  exact (pow_left_inj₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).mp
    (by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), hh])

lemma unit_norm (hM : IsFeasible M) (hW : IsGramOfBlock M W) (i : Fin n) :
    ‖unitVec (raw W i)‖ = 1 := by
  rw [unitVec, norm_smul, raw_norm hM hW, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (by positivity)]

lemma unit_inner (hM : IsFeasible M) (hW : IsGramOfBlock M W)
    (i j : Fin n) (hij : i ≠ j) :
    inner ℝ (unitVec (raw W i)) (unitVec (raw W j)) = -(1+2*xval M i j)/3 := by
  rw [unitVec, unitVec, real_inner_smul_left, inner_smul_right,
    raw_norm hM hW, raw_norm hM hW, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num),
    raw_inner hW, Fin.sum_univ_three]
  simp only [entry_site hM _ i j hij, xval, Fin.succ_zero_eq_one]
  change (3:ℝ)⁻¹ * (entry M (idStr n) (pairStr 1 i j) +
      entry M (idStr n) (pairStr 2 i j) + entry M (idStr n) (pairStr 3 i j)) = _
  ring

end GP


set_option autoImplicit false
open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory
namespace GP
variable {n d : ℕ} {M : Matrix (P2 n) (P2 n) ℝ}
    {W : Fin n → Fin 3 → Fin d → ℝ}

lemma scale_unit {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) (r : ℝ) (hr : 0 < r) :
    unitVec (r • x) = unitVec x := by
  unfold unitVec
  rw [norm_smul, Real.norm_of_nonneg hr.le, smul_smul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hr.ne',
    mul_one]

def proj (W : Fin n → Fin 3 → Fin d → ℝ) (z : Z d) (i : Fin n) (a : Fin 3) :=
  ∑ σ, ∑ c, z a σ c * W i σ c

lemma project (hM : IsFeasible M) (hW : IsGramOfBlock M W) (z : Z d) (i : Fin n) :
    gaussianProject R z (unitVec (raw W i)) =
      (Real.sqrt 3)⁻¹ • (WithLp.toLp 2 (proj W z i) : EuclideanSpace ℝ (Fin 3)) := by
  ext a
  rw [unitVec, raw_norm hM hW]
  change (∑ b, R a b z * ((Real.sqrt 3)⁻¹ * raw W i b)) = (Real.sqrt 3)⁻¹ * proj W z i a
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := d)), Fintype.sum_prod_type]
  simp only [R, raw, WithLp.ofLp_toLp, Equiv.symm_apply_apply, proj, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun c _ => by ring

lemma gp_dot (hM : IsFeasible M) (hW : IsGramOfBlock M W) (z : Z d) (i j : Fin n) :
    gpBloch W z i ⬝ᵥ gpBloch W z j =
    inner ℝ (unitVec (gaussianProject R z (unitVec (raw W i))))
      (unitVec (gaussianProject R z (unitVec (raw W j)))) := by
  rw [project hM hW, project hM hW, scale_unit _ _ (by positivity), scale_unit _ _ (by positivity),
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp only [star_trivial, unitVec, EuclideanSpace.norm_eq, Real.norm_eq_abs,
    sq_abs, WithLp.ofLp_smul]
  simp only [gpBloch, QMCTriFree.Circuit.normalize, dotProduct, sq, proj, Pi.smul_apply]

lemma uv_le {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) : ‖unitVec x‖ ≤ 1 := by
  rw [unitVec, norm_smul, Real.norm_of_nonneg (by positivity)]
  rcases eq_or_ne x 0 with rfl|hx
  · simp
  exact (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)).le

instance instGaussVec (k : ℕ) : IsProbabilityMeasure (gaussVec k) := by
  unfold gaussVec
  infer_instance
instance instGaussZ (k : ℕ) : IsProbabilityMeasure (gaussZ k) := by
  unfold gaussZ
  infer_instance

lemma dot_int (hM : IsFeasible M) (hW : IsGramOfBlock M W) (i j : Fin n) :
    Integrable (fun z => gpBloch W z i ⬝ᵥ gpBloch W z j) (gaussZ d) := by
  apply Integrable.mono' (integrable_const (1:ℝ)) (Measurable.aestronglyMeasurable _)
  · exact Filter.Eventually.of_forall fun z => by
      rw [gp_dot hM hW]
      exact (norm_inner_le_norm _ _).trans (mul_le_one₀ (uv_le _) (norm_nonneg _) (uv_le _))
  · unfold gpBloch QMCTriFree.Circuit.normalize dotProduct
    fun_prop

lemma gp_formula (hM : IsFeasible M) (hW : IsGramOfBlock M W) (i j : Fin n) (hij : i ≠ j) :
    (∫ z, Eij (gpBloch W z) i j ∂(gaussZ d)) = fGP (xval M i j) := by
  have he : (∫ z, gpBloch W z i ⬝ᵥ gpBloch W z j ∂(gaussZ d)) =
      F 3 (-(1+2*xval M i j)/3) := by
    simp_rw [gp_dot hM hW]
    rw [← unit_inner hM hW i j hij]
    exact lemma_4 (by decide) _ _ (unit_norm hM hW i) (unit_norm hM hW j)
      _ _ (R_gauss (d := d) (gaussianReal 0 1))
  unfold Eij
  rw [integral_const_mul, integral_sub (integrable_const _) (dot_int hM hW _ _), he]
  simp only [integral_const, probReal_univ, one_smul, F, fGP, Nat.cast_ofNat,
    Fcoef, show (3:ℝ)/2+1 = 5/2 by norm_num]
  ring
end GP



set_option autoImplicit false
open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory
namespace QTri
abbrev V := Fin 3 → ℝ
abbrev Mat := Matrix Bool Bool ℂ

lemma p_mul (x y : V) :
    pauliVec x * pauliVec y = ((x ⬝ᵥ y : ℝ) : ℂ) • (1 : Mat) + Complex.I • pauliVec (x ⨯₃ y) := by
  ext i j : 1
  cases i <;> cases j <;> apply Complex.ext <;>
    simp [pauliVec, pauli1, Fin.sum_univ_three, QAlgorithms.pauliX, QAlgorithms.pauliY,
      QAlgorithms.pauliZ, Matrix.mul_apply, cross_apply, vec3_dotProduct] <;> ring

lemma p_trace (x : V) : (pauliVec x).trace = 0 := by
  simp [pauliVec, pauli1, Fin.sum_univ_three, QAlgorithms.pauliX, QAlgorithms.pauliY,
    QAlgorithms.pauliZ, Matrix.trace, Matrix.diag]

lemma p_zero : pauliVec 0 = 0 := by simp [pauliVec]
lemma p_sq {x : V} (h : x ⬝ᵥ x = 1) : pauliVec x * pauliVec x = 1 := by
  simp [p_mul, h, p_zero]

lemma tr_rho (x : V) : (rho1 x).trace = 1 := by
  simp [rho1, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, p_trace]

end QTri

open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory
namespace QTri
lemma gauss_dot {d : ℕ} {u : Fin d → ℝ} (hu : u ≠ 0) :
    ∀ᵐ x ∂(gaussVec d), x ⬝ᵥ u ≠ 0 := by
  let U : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 u
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) U
  have hU : U ≠ 0 := by intro h; exact hu (congrArg WithLp.ofLp h)
  have hL : L ≠ 0 := by simpa [L] using hU
  have hh : MeasurePreserving (WithLp.toLp 2) (gaussVec d) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have he : (stdGaussian (EuclideanSpace ℝ (Fin d))).map L =
      gaussianReal 0 (‖L‖^2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, variance_dual_stdGaussian, integral_strongDual_stdGaussian]
  have hae : ∀ᵐ x ∂(stdGaussian (EuclideanSpace ℝ (Fin d))), L x ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    change stdGaussian _ (L ⁻¹' ({0} : Set ℝ)) = 0
    rw [← Measure.map_apply L.continuous.measurable (measurableSet_singleton _), he]
    apply gaussianReal_absolutelyContinuous _ _ (measure_singleton _)
    exact (Real.toNNReal_pos.mpr (by positivity)).ne'
  filter_upwards [hh.quasiMeasurePreserving.ae hae] with x hx
  simpa [L, U, EuclideanSpace.inner_eq_star_dotProduct] using hx

def perp (u g : V) := g - (g ⬝ᵥ u) • u

lemma perp_orth {u : V} (hu : u ⬝ᵥ u = 1) (g : V) : perp u g ⬝ᵥ u = 0 := by
  simp [perp, sub_dotProduct, smul_dotProduct, hu]

lemma perp_ne {u : V} (hu : u ⬝ᵥ u = 1) :
    ∀ᵐ g ∂(gaussVec 3), perp u g ≠ 0 := by
  have h : ∃ x, perp u x ≠ 0 := by
    by_contra! h
    have hh (i : Fin 3) : (1:ℝ) = u i * u i := by
      have hi := congrFun (sub_eq_zero.mp (h (Pi.single i 1))) i
      simpa [Pi.single_apply, dotProduct] using hi
    rw [vec3_dotProduct, ← hh, ← hh, ← hh] at hu
    norm_num at hu
  obtain ⟨x, hx⟩ := h
  filter_upwards [gauss_dot hx] with g hg
  intro he
  apply hg
  calc
    _ = ((g ⬝ᵥ u) • u) ⬝ᵥ perp u x := congrArg (· ⬝ᵥ perp u x) (sub_eq_zero.mp he)
    _ = 0 := by rw [smul_dotProduct, dotProduct_comm u (perp u x), perp_orth hu, smul_zero]

lemma normal_unit {x : V} (hx : x ≠ 0) :
    QMCTriFree.Circuit.normalize x ⬝ᵥ QMCTriFree.Circuit.normalize x = 1 := by
  have hp : 0 < x ⬝ᵥ x := lt_of_le_of_ne
    (Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
  rw [QMCTriFree.Circuit.normalize, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']

variable {n : ℕ}
instance instGaussG (n : ℕ) : IsProbabilityMeasure (gaussG n) := by
  unfold gaussG gaussVec; infer_instance

lemma equator_unit {v : Fin n → V} (hv : ∀ i, v i ⬝ᵥ v i = 1) :
    ∀ᵐ g ∂(gaussG n), ∀ i, equator v g i ⬝ᵥ equator v g i = 1 := by
  rw [ae_all_iff]
  intro i
  have : IsProbabilityMeasure (gaussVec 3) := by unfold gaussVec; infer_instance
  filter_upwards [(measurePreserving_eval (fun _ : Fin n => gaussVec 3) i).quasiMeasurePreserving.ae (perp_ne (hv i))]
    with g hg
  exact normal_unit hg
end QTri

set_option autoImplicit false
open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory
namespace QTri
/- Pauli string algebra adapted from the Prove2Me submissions by shivm
(3af6021b-be92-4f4a-b2fa-dbbb2a9111c0) and kmehltretter82
(cb0e8ed9-86be-46e8-bddc-ee1478948961), licensed under Apache-2.0. -/
theorem kA_mul {n : ℕ} (A B : Fin n → Matrix Bool Bool ℂ) :
    QAlgorithms.kronAll A * QAlgorithms.kronAll B = QAlgorithms.kronAll (fun q => A q * B q) := by
  ext y z
  simp only [QAlgorithms.kronAll, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.prod_mul_distrib]

theorem kA_ct {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    (QAlgorithms.kronAll A)ᴴ = QAlgorithms.kronAll (fun q => (A q)ᴴ) := by
  ext y z
  simp only [QAlgorithms.kronAll, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

theorem kA_one {n : ℕ} :
    QAlgorithms.kronAll (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext y z
  simp [QAlgorithms.kronAll, Matrix.one_apply, Finset.prod_boole, funext_iff]

variable {n : ℕ}
abbrev Ed (n : ℕ) := Fin n × Fin n

lemma kA_trace (A : Fin n → Mat) :
    (QAlgorithms.kronAll A).trace = ∏ k : Fin n, (A k).trace := by
  simp only [QAlgorithms.kronAll, Matrix.trace, Matrix.diag, Matrix.of_apply]
  exact (Fintype.prod_sum (fun k b => A k b b)).symm

lemma embed_mul (i : Fin n) (A B : Mat) : embed i A * embed i B = embed i (A * B) := by
  unfold embed
  rw [kA_mul]
  congr 1
  funext k
  split <;> simp

lemma embed_comm {i j : Fin n} (hij : i ≠ j) (A B : Mat) : Commute (embed i A) (embed j B) := by
  unfold Commute SemiconjBy embed
  rw [kA_mul, kA_mul]
  congr 1
  funext k
  by_cases hk : k = i
  · simp [hk,hij]
  simp [hk]

lemma p_herm (x : V) : (pauliVec x)ᴴ = pauliVec x := by
  ext i j
  cases i <;> cases j <;>
    simp [pauliVec, pauli1, Fin.sum_univ_three, QAlgorithms.pauliX, QAlgorithms.pauliY,
      QAlgorithms.pauliZ, Matrix.conjTranspose_apply]

def P (v : Fin n → V) (i : Fin n) := embed i (pauliVec (v i))
def PP (v : Fin n → V) (e : Ed n) := P v e.1 * P v e.2

lemma P_herm (v : Fin n → V) (i : Fin n) : (P v i)ᴴ = P v i := by
  unfold P embed
  rw [kA_ct]
  congr 1
  funext k
  split <;> simp [p_herm]

lemma P_sq {v : Fin n → V} (hv : ∀ i, v i ⬝ᵥ v i = 1) (i : Fin n) : P v i * P v i = 1 := by
  rw [P, embed_mul, p_sq (hv i)]
  simp [embed, kA_one]

lemma P_comm (v : Fin n → V) (i j : Fin n) : Commute (P v i) (P v j) := by
  by_cases hij : i = j
  · subst j; exact Commute.refl _
  exact embed_comm hij _ _

lemma PP_herm (v : Fin n → V) (e : Ed n) : (PP v e)ᴴ = PP v e := by
  rw [PP, Matrix.conjTranspose_mul, P_herm, P_herm, (P_comm v _ _).eq]

lemma PP_sq {v : Fin n → V} (hv : ∀ i, v i ⬝ᵥ v i = 1) (e : Ed n) : PP v e * PP v e = 1 := by
  rw [PP, (P_comm v _ _).mul_mul_mul_comm, P_sq hv, P_sq hv, one_mul]

end QTri

open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory
namespace QTri
variable {n : ℕ}
def turn (A : Op n) (t : ℝ) : Op n :=
  (Real.cos t : ℂ) • 1 + (Complex.I * Real.sin t) • A

lemma turn_adj {A : Op n} (ha : Aᴴ = A) (t : ℝ) :
    (turn A t)ᴴ = turn A (-t) := by
  simp [turn,ha,Matrix.conjTranspose_smul, -Complex.ofReal_cos, -Complex.ofReal_sin]

lemma turn_add {A : Op n} (ha : A*A = 1) (t r : ℝ) :
    turn A t * turn A r = turn A (t+r) := by
  simp only [turn, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, mul_one,
    ha, Real.cos_add, Real.sin_add, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  have rearr (a b c d : Op n) : a+b+(c+d) = a+d+(b+c) := by abel
  rw [rearr, ← add_smul, ← add_smul]
  congr 2 <;> apply Complex.ext <;> simp <;> ring

lemma turn_unit {A : Op n} (hh : Aᴴ = A) (ha : A*A = 1) (t : ℝ) :
    (turn A t)ᴴ * turn A t = 1 := by
  rw [turn_adj hh, turn_add ha, neg_add_cancel]
  simp [turn]

def turns (m : Fin n → V) (r : Ed n → ℝ) (e : Ed n) := turn (PP m e) (r e)

lemma circuit_turns (m v : Fin n → V) (w θ : Fin n → Fin n → ℝ) :
    circuit w θ v m = ((edgeList w).map (turns m (fun e =>
      sgn (zval v m e.1 e.2)*θ e.1 e.2))).prod := by
  unfold circuit
  congr 2
  funext e
  simp only [turns, turn, PP, P, sgn, gate]
  split <;> simp

end QTri

open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory
namespace QTri
variable {n : ℕ} {w θ : Fin n → Fin n → ℝ} {M : Matrix (P2 n) (P2 n) ℝ}
abbrev St (n : ℕ) := QAlgorithms.Qubits n → ℂ

def mass (ψ : St n) := ∑ i, ‖ψ i‖^2

lemma mass_nn (ψ : St n) : 0 ≤ mass ψ := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma mass_eq (ψ : St n) : star ψ ⬝ᵥ ψ = (mass ψ : ℂ) := by
  simp [mass,dotProduct,Complex.sq_norm,Complex.mul_conj, mul_comm]

lemma expect_le (hM : IsOptimal w M) (ψ : St n) :
    (expect (qmcH w) ψ).re ≤ mass ψ * qmcValue w := by
  have hbd : BddAbove (Set.range (fun φ : UnitVec n => (expect (qmcH w) φ.1).re)) := by
    refine ⟨lasserreObj w M, ?_⟩
    rintro _ ⟨φ,rfl⟩
    obtain ⟨M',hf,he⟩ := (theorem_6 w).1 φ
    dsimp only
    rw [← he]
    exact hM.2 M' hf
  rcases (mass_nn ψ).eq_or_lt with hz|hp
  · have hh : ψ = 0 := by
      ext i : 1
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖ψ j‖)).mp hz.symm i (Finset.mem_univ _)
      simpa using h
    subst ψ
    simp [expect, mass]
  let r := (Real.sqrt (mass ψ))⁻¹
  have hs : r*r = (mass ψ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hp.le]
  have hu : star ((r:ℂ) • ψ) ⬝ᵥ ((r:ℂ) • ψ) = 1 := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, mass_eq, smul_eq_mul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, hs,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hp.ne', Complex.ofReal_one]
  have hh : (expect (qmcH w) ((r:ℂ) • ψ)).re ≤ qmcValue w :=
    le_ciSup hbd (⟨_,hu⟩ : UnitVec n)
  rw [expect, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, hs,
    Complex.re_ofReal_mul] at hh
  exact (inv_mul_le_iff₀ hp).mp hh

lemma trace_cols (A T : Op n) :
    energy A (T*Tᴴ) = ∑ j, (expect A (fun i => T i j)).re := by
  rw [energy, ← mul_assoc, Matrix.trace_mul_comm]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    expect, dotProduct, Matrix.mulVec]

lemma mass_sum {T : Op n} (h : (T*Tᴴ).trace = 1) : (∑ j, mass (fun i => T i j)) = 1 := by
  have he := trace_cols 1 T
  simp only [energy, one_mul, h, Complex.one_re, expect, Matrix.one_mulVec, mass_eq,
    Complex.ofReal_re] at he
  exact he.symm

lemma unit_bdd {T : Op n} (h : (T*Tᴴ).trace = 1) (i j : QAlgorithms.Qubits n) : ‖T i j‖ ≤ 1 := by
  have h1 : mass (fun i => T i j) ≤ 1 := by
    rw [← mass_sum h]
    exact Finset.single_le_sum (f := fun j => mass (fun i => T i j))
      (fun _ _ => mass_nn _) (Finset.mem_univ j)
  have h2 : ‖T i j‖^2 ≤ mass (fun i => T i j) :=
    Finset.single_le_sum (f := fun i => ‖T i j‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith

lemma energy_le {T : Op n} (h : (T*Tᴴ).trace = 1) (hM : IsOptimal w M) :
    energy (qmcH w) (T*Tᴴ) ≤ qmcValue w := by
  rw [trace_cols]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun j _ => expect_le hM (fun i => T i j))).trans
  rw [← Finset.sum_mul, mass_sum h, one_mul]

def bd (A : Op n) := ∑ i, ∑ j, ‖A i j‖ * ∑ _ : QAlgorithms.Qubits n, (1:ℝ)

lemma energy_bound {T : Op n} (h : (T*Tᴴ).trace = 1) (A : Op n) :
    ‖energy A (T*Tᴴ)‖ ≤ bd A := by
  rw [energy, Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, bd]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, Matrix.conjTranspose_apply, norm_star]
  exact mul_le_one₀ (unit_bdd h j k) (norm_nonneg _) (unit_bdd h i k)
end QTri

open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory
namespace QTri
open GP
variable {n d : ℕ} {w θ : Fin n → Fin n → ℝ} {M : Matrix (P2 n) (P2 n) ℝ}
  {v m : Fin n → V} {W : Fin n → Fin 3 → Fin d → ℝ}

lemma rho_idem {x : V} (hx : x ⬝ᵥ x = 1) : rho1 x * (rho1 x)ᴴ = rho1 x := by
  rw [rho1, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    p_herm, Matrix.smul_mul, Matrix.mul_smul, add_mul, one_mul, mul_add, p_sq hx, mul_one]
  rw [add_comm (pauliVec x) 1, ← two_smul ℂ, smul_smul, smul_smul]
  norm_num

lemma unit_circ (hm : ∀ i, m i ⬝ᵥ m i = 1) (w θ : Fin n → Fin n → ℝ) (v : Fin n → V) :
    (circuit w θ v m)ᴴ * circuit w θ v m = 1 := by
  rw [circuit_turns]
  generalize edgeList w = l
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons,List.prod_cons, Matrix.conjTranspose_mul]
    rw [mul_assoc, ← mul_assoc _ (turns m _ e), turns, turn_unit (PP_herm m e) (PP_sq hm e), one_mul]
    exact ih

lemma density (hv : ∀ i, v i ⬝ᵥ v i = 1) (hm : ∀ i, m i ⬝ᵥ m i = 1)
    (w θ : Fin n → Fin n → ℝ) :
    ∃ T : Op n, outState w θ v m = T*Tᴴ ∧ (T*Tᴴ).trace = 1 := by
  have hr : rho0 v * (rho0 v)ᴴ = rho0 v := by
    unfold rho0
    rw [kA_ct, kA_mul]
    congr 1
    funext i
    exact rho_idem (hv i)
  refine ⟨circuit w θ v m * rho0 v, ?_, ?_⟩
  · rw [outState, Matrix.conjTranspose_mul, ← mul_assoc, mul_assoc _ (rho0 v) (rho0 v)ᴴ, hr]
  rw [Matrix.conjTranspose_mul, ← mul_assoc, mul_assoc _ (rho0 v) (rho0 v)ᴴ, hr, Matrix.trace_mul_cycle,
    unit_circ hm, one_mul, rho0, kA_trace]
  simp [tr_rho]

lemma row_preserving (a : Fin 3) : MeasurePreserving (fun z : Z d => fun b => R a b z)
    (gaussZ d) (gaussVec (3*d)) := by
  let G := fun z : Fin (3 * (3 * d)) => R (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2
  have h : (∀ i, Measurable (G i)) ∧ iIndepFun G (gaussZ d) ∧
      ∀ i, Measure.map (G i) (gaussZ d) = gaussianReal 0 1 := R_gauss _
  let f := fun b : Fin (3*d) => finProdFinEquiv (a,b)
  have he : (fun z : Z d => fun b => R a b z) = fun z b => G (f b) z := by
    funext z b
    simp only [G,f,Equiv.symm_apply_apply]
  rw [he]
  have hi : Function.Injective f := fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2
  have hh := iIndepFun.precomp hi h.2.1
  refine ⟨measurable_pi_lambda _ (fun b => h.1 _), ?_⟩
  exact (hh.map_fun_eq_pi_map (fun b => (h.1 _).aemeasurable)).trans
    (congrArg Measure.pi (funext fun b => h.2.2 _))

lemma gp_unit (hM : IsFeasible M) (hW : IsGramOfBlock M W) :
    ∀ᵐ z ∂(gaussZ d), ∀ i, gpBloch W z i ⬝ᵥ gpBloch W z i = 1 := by
  rw [ae_all_iff]
  intro i
  have hu : (raw W i).ofLp ≠ 0 := by
    intro h
    have he : raw W i = 0 := by ext j; exact congrFun h j
    have hh := raw_norm hM hW i
    rw [he,norm_zero] at hh
    exact (by positivity : 0 < Real.sqrt 3).ne hh
  filter_upwards [(row_preserving (d := d) 0).quasiMeasurePreserving.ae (gauss_dot hu)] with z hz
  apply normal_unit
  intro hh
  apply hz
  have h0 := congrFun hh 0
  rw [dotProduct, ← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := d)), Fintype.sum_prod_type]
  simpa only [raw, R, Equiv.symm_apply_apply, WithLp.ofLp_toLp, Pi.zero_apply] using h0

end QTri

open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory
namespace QTri
open GP
variable {n d : ℕ} {w θ : Fin n → Fin n → ℝ} {M : Matrix (P2 n) (P2 n) ℝ}
  {v m : Fin n → V} {W : Fin n → Fin 3 → Fin d → ℝ}

@[fun_prop] lemma p_cts : Continuous pauliVec := by unfold pauliVec; fun_prop
@[fun_prop] lemma r_cts : Continuous rho1 := by unfold rho1; fun_prop
@[fun_prop] lemma r0_cts : Continuous (rho0 (n := n)) := by
  apply continuous_matrix
  intro i j
  simp only [rho0,QAlgorithms.kronAll,Matrix.of_apply]
  apply continuous_finsetProd
  intro k _
  exact (r_cts.comp (continuous_apply _)).matrix_elem _ _

@[fun_prop] lemma embed_cts (i : Fin n) : Continuous (embed i) := by
  apply continuous_matrix
  intro x y
  simp only [embed,QAlgorithms.kronAll,Matrix.of_apply]
  apply continuous_finsetProd
  intro k _
  by_cases h : k = i
  · simp only [if_pos h]; exact continuous_id.matrix_elem _ _
  simp only [if_neg h]; exact continuous_const

@[fun_prop] lemma z_cts (i j : Fin n) :
    Continuous (fun p : (Fin n → V) × (Fin n → V) => zval p.1 p.2 i j) := by
  unfold zval
  apply Continuous.matrix_trace
  fun_prop

@[fun_prop] lemma energy_cts (A : Op n) : Continuous (energy A) := by
  exact Complex.continuous_re.comp ((continuous_const (y := A)).mul continuous_id).matrix_trace

lemma sig_meas : Measurable sgn := by
  unfold sgn
  apply Measurable.ite _ measurable_const measurable_const
  exact (measurableSet_le measurable_const Complex.measurable_arg).inter
    (measurableSet_lt Complex.measurable_arg measurable_const)

local instance msOp : MeasurableSpace (Op n) := borel _
local instance bsOp : BorelSpace (Op n) := ⟨rfl⟩
local instance scOp : SecondCountableTopology (Op n) :=
  inferInstanceAs (SecondCountableTopology (QAlgorithms.Qubits n → QAlgorithms.Qubits n → ℂ))
local instance mulOp : MeasurableMul₂ (Op n) := ⟨continuous_mul.measurable⟩

lemma Umeas (w θ : Fin n → Fin n → ℝ) :
    Measurable (fun p : (Fin n → V) × (Fin n → V) => circuit w θ p.1 p.2) := by
  unfold circuit
  generalize edgeList w = l
  induction l with
  | nil => simp
  | cons e l ih =>
    have hc : Continuous (fun p : (Fin n → V) × ℝ =>
        gate p.1 p.2 (θ e.1 e.2) e.1 e.2) := by
      unfold gate
      fun_prop
    exact (hc.measurable.comp (measurable_snd.prodMk
      (sig_meas.comp (z_cts e.1 e.2).measurable))).mul ih

lemma out_meas (w θ : Fin n → Fin n → ℝ) :
    Measurable (fun p : (Fin n → V) × (Fin n → V) => outState w θ p.1 p.2) := by
  have hc : Continuous (fun A : Op n => Aᴴ) := continuous_id.matrix_conjTranspose
  exact ((Umeas w θ).mul (r0_cts.measurable.comp measurable_fst)).mul
    (hc.measurable.comp (Umeas w θ))

abbrev Draw (d n : ℕ) := Z d × (Fin n → V)
def law (d n : ℕ) := (gaussZ d).prod (gaussG n)
instance law_prob : IsProbabilityMeasure (law d n) := by unfold law; infer_instance
def sample (W : Fin n → Fin 3 → Fin d → ℝ) (p : Draw d n) :=
  (gpBloch W p.1, equator (gpBloch W p.1) p.2)

set_option maxHeartbeats 600000 in
lemma sample_meas (W : Fin n → Fin 3 → Fin d → ℝ) : Measurable (sample W) := by
  have h : Measurable (gpBloch W) := by
    unfold gpBloch QMCTriFree.Circuit.normalize dotProduct
    fun_prop
  have h' : Measurable (fun p : (Fin n → V) × (Fin n → V) => equator p.1 p.2) := by
    unfold equator QMCTriFree.Circuit.normalize dotProduct
    fun_prop
  exact (h.comp measurable_fst).prodMk (h'.comp ((h.comp measurable_fst).prodMk measurable_snd))

def state (w θ : Fin n → Fin n → ℝ) (W : Fin n → Fin 3 → Fin d → ℝ) (p : Draw d n) :=
  outState w θ (sample W p).1 (sample W p).2

lemma ae_den (w θ : Fin n → Fin n → ℝ) (hM : IsFeasible M) (hW : IsGramOfBlock M W) :
    ∀ᵐ p ∂(law d n), ∃ T : Op n, state w θ W p = T*Tᴴ ∧ (T*Tᴴ).trace = 1 := by
  let good := fun v : Fin n → V => ∀ i, v i ⬝ᵥ v i = 1
  have hg : MeasurableSet {v | good v} := by
    simp only [good, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun (by unfold dotProduct; fun_prop)
      measurable_const
  have hh : ∀ᵐ p ∂(law d n), good (sample W p).1 ∧ good (sample W p).2 := by
    apply (Measure.ae_prod_iff_ae_ae _).mpr
    · filter_upwards [gp_unit hM hW] with z hz
      filter_upwards [equator_unit hz] with g hg'
      exact ⟨hz,hg'⟩
    exact ((sample_meas W).fst hg).inter ((sample_meas W).snd hg)
  filter_upwards [hh] with p hp
  exact density hp.1 hp.2 w θ

lemma energy_int (w θ : Fin n → Fin n → ℝ) (hM : IsFeasible M)
    (hW : IsGramOfBlock M W) (A : Op n) :
    Integrable (fun p => energy A (state w θ W p)) (law d n) := by
  apply Integrable.of_bound (C := bd A)
    (((energy_cts A).measurable.comp ((out_meas w θ).comp (sample_meas W))).aestronglyMeasurable)
  filter_upwards [ae_den w θ hM hW] with p hp
  obtain ⟨T,he,ht⟩ := hp
  change ‖energy A (state w θ W p)‖ ≤ _
  rw [he]
  exact energy_bound ht _
end QTri


open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory
namespace QTri
open GP
variable {n d : ℕ} {w θ : Fin n → Fin n → ℝ} {M : Matrix (P2 n) (P2 n) ℝ}
  {β : ℝ} {i j : Fin n} {W : Fin n → Fin 3 → Fin d → ℝ}

lemma edge_integral (hw : IsWeightedGraph w) (htf : IsTriangleFree w)
    (hM : IsFeasible M) (hW : IsGramOfBlock M W) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hij : i ≠ j) (hwij : w i j ≠ 0) :
    Fβ β (xval M i j) ≤ ∫ p, energy (hEdge i j) (state w (thetaOf β M) W p) ∂law d n := by
  have he : Integrable (fun p => energy (hEdge i j) (state w (thetaOf β M) W p))
      ((gaussZ d).prod (gaussG n)) := energy_int w (thetaOf β M) hM hW _
  have hp : Integrable (fun z => Eij (gpBloch W z) i j) (gaussZ d) :=
    ((integrable_const (1:ℝ)).sub (dot_int hM hW i j)).const_mul _
  let b := bracket β (xval M i j)
  have hi := hp.mul_const b
  have ht : fGP (xval M i j) * b ≤ (∫ z, Eij (gpBloch W z) i j ∂gaussZ d) * b := by
    by_cases h : 0 ≤ b
    · exact mul_le_mul_of_nonneg_right (lemma_13 M hM W hW i j hij) h
    rw [gp_formula hM hW i j hij]
  apply ht.trans
  rw [law, integral_prod _ he, ← integral_mul_const]
  apply integral_mono_ae hi he.integral_prod_left
  filter_upwards [gp_unit hM hW] with z hz
  exact lemma_18 w hw htf M hM β hb hb' (gpBloch W z) hz i j hij hwij

lemma obj (w : Fin n → Fin n → ℝ) (hM : IsFeasible M) :
    lasserreObj w M = ∑ i, ∑ j, (if i < j then w i j * (1+xval M i j) else 0) := by
  unfold lasserreObj
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split
  next hij =>
    rw [entry_site hM _ i j hij.ne, entry_site hM _ i j hij.ne, entry_site hM _ i j hij.ne, xval]
    ring
  rfl

lemma alg_sum (w : Fin n → Fin n → ℝ) (hM : IsFeasible M) (hW : IsGramOfBlock M W)
    (β : ℝ) :
    algEnergy w M W β =
      ∑ i, ∑ j, (if i < j then w i j *
        ∫ p, energy (hEdge i j) (state w (thetaOf β M) W p) ∂law d n else 0) := by
  let f := fun i j (p : Draw d n) =>
    if i < j then w i j * energy (hEdge i j) (state w (thetaOf β M) W p) else 0
  have hi (i j : Fin n) : Integrable (f i j) (law d n) := by
    by_cases h : i < j
    · simpa only [f, if_pos h] using (energy_int w (thetaOf β M) hM hW (hEdge i j)).const_mul (w i j)
    simp [f,h]
  have he (p : Draw d n) : energy (qmcH w) (state w (thetaOf β M) W p) = ∑ i, ∑ j, f i j p := by
    simp only [energy, qmcH, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold f
    split
    · rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; rfl
    simp
  change (∫ p, energy (qmcH w) (state w (thetaOf β M) W p) ∂law d n) = _
  simp_rw [he]
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum Finset.univ (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · simp only [f, if_pos h, integral_const_mul]
  simp [h,f]

lemma low (hw : IsWeightedGraph w) (htf : IsTriangleFree w)
    (hM : IsOptimal w M) (hW : IsGramOfBlock M W) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hF : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (582 / 1000 : ℝ) * (1 + x) ≤ Fβ β x) :
    (582 / 1000 : ℝ) * qmcValue w ≤ algEnergy w M W β := by
  apply (mul_le_mul_of_nonneg_left ((theorem_6 w).2 M hM)
    (by norm_num : (0:ℝ) ≤ 582/1000)).trans
  rw [obj w hM.1, alg_sum w hM.1 hW, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split
  next hij =>
    by_cases hwij : w i j = 0
    · simp [hwij]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      ((hF _ (QTriBounds.x_bounds hM.1 hij.ne hwij)).trans
        (edge_integral hw htf hM.1 hW hb hb' hij.ne hwij)) (hw.2 i j)
  simp

lemma high (hM : IsOptimal w M) (hW : IsGramOfBlock M W) (β : ℝ) :
    algEnergy w M W β ≤ qmcValue w := by
  change (∫ p, energy (qmcH w) (state w (thetaOf β M) W p) ∂law d n) ≤ _
  have he : ∀ᵐ p ∂(law d n), energy (qmcH w) (state w (thetaOf β M) W p) ≤ qmcValue w := by
    filter_upwards [ae_den w (thetaOf β M) hM.1 hW] with p hp
    obtain ⟨T, h, ht⟩ := hp
    rw [h]; exact energy_le ht hM
  simpa using integral_mono_ae (energy_int w (thetaOf β M) hM.1 hW (qmcH w))
    (integrable_const (qmcValue w)) he
end QTri

theorem solution {n D : ℕ} (w : Fin n → Fin n → ℝ) (hw : IsWeightedGraph w)
    (_hnorm : IsNormalized w) (htf : IsTriangleFree w)
    (M : Matrix (P2 n) (P2 n) ℝ) (hM : IsOptimal w M)
    (W : Fin n → Fin 3 → Fin D → ℝ) (hW : IsGramOfBlock M W)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hF : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (582 / 1000 : ℝ) * (1 + x) ≤ Fβ β x) :
    (582 / 1000 : ℝ) * qmcValue w ≤ algEnergy w M W β ∧ algEnergy w M W β ≤ qmcValue w :=
  ⟨QTri.low hw htf hM hW hβ0 hβ1 hF, QTri.high hM hW β⟩
