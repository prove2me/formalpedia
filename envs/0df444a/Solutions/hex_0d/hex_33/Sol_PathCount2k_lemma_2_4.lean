-- Prove2me | solution 1 for PathCount2k.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:50:08.634131+00:00
-- url     : https://prove2.me/submissions/feaba7be-1038-46ad-8276-29382f5893b8

import Mathlib
import Definitions.hex_31.hex_01.Def_PathCount2k_Graph
import Definitions.hex_90.hex_9a.Def_PathCount2k_Exterior
import Definitions.hex_c4.hex_1f.Def_PathCount2k_Gaussian

open MeasureTheory ProbabilityTheory

open PathCount2k

namespace P2M_0d33c8ab

open scoped ENNReal NNReal Matrix

/-- All finite moments. -/
def AM {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) : Prop :=
  ∀ p : ℕ, MemLp f p μ

section AM
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma AM.integrable {f : Ω → ℝ} (hf : AM μ f) : Integrable f μ :=
  memLp_one_iff_integrable.mp (by simpa using hf 1)

lemma AM.add {f g : Ω → ℝ} (hf : AM μ f) (hg : AM μ g) : AM μ (fun x => f x + g x) :=
  fun p => (hf p).add (hg p)

lemma holder_two (p : ℕ) :
    ENNReal.HolderTriple ((2 * p : ℕ) : ℝ≥0∞) ((2 * p : ℕ) : ℝ≥0∞) (p : ℝ≥0∞) := by
  constructor
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · push_cast
    rw [← two_mul, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
      ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

lemma AM.mul {f g : Ω → ℝ} (hf : AM μ f) (hg : AM μ g) : AM μ (fun x => f x * g x) := by
  intro p
  have := holder_two p
  exact (hg (2 * p)).mul' (hf (2 * p))

lemma AM.const [IsFiniteMeasure μ] (c : ℝ) : AM μ (fun _ => c) := fun _ => memLp_const c

lemma AM.sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, AM μ (f i)) :
    AM μ (fun x => ∑ i ∈ s, f i x) :=
  fun p => memLp_finsetSum s fun i hi => hf i hi p

lemma AM.prod [IsFiniteMeasure μ] {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, AM μ (f i)) : AM μ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AM.const (μ := μ) 1
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma AM.comp_eval {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    {ν : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (ν i)] (i : ι) {h : E i → ℝ}
    (hh : AM (ν i) h) : AM (Measure.pi ν) (fun x => h (x i)) :=
  fun p => (hh p).comp_measurePreserving (measurePreserving_eval ν i)

lemma AM.gauss (m : ℝ) (v : ℝ≥0) : AM (gaussianReal m v) (fun x => x) :=
  fun p => memLp_id_gaussianReal' p (ENNReal.natCast_ne_top p)

end AM

/-! ## Integrals over constant pi measures -/

section PiInt
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E] (ρ : Measure E)
  [IsProbabilityMeasure ρ]

lemma int_one (i : ι) (f : E → ℝ) :
    ∫ x : ι → E, f (x i) ∂(Measure.pi fun _ => ρ) = ∫ y, f y ∂ρ := by
  have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : ι => ρ)
    (fun l => if l = i then f else fun _ => 1)
  have h1 : ∀ x : ι → E, ∏ l, (if l = i then f else fun _ => (1 : ℝ)) (x l) = f (x i) := by
    intro x
    rw [Fintype.prod_eq_single i]
    · simp
    · intro l hl; simp [hl]
  have h2 : ∏ l, ∫ y, (if l = i then f else fun _ => (1 : ℝ)) y ∂ρ = ∫ y, f y ∂ρ := by
    rw [Fintype.prod_eq_single i]
    · simp
    · intro l hl; simp [hl]
  simp only [h1, h2] at h
  exact h

lemma int_two {i j : ι} (hij : i ≠ j) (f h : E → ℝ) :
    ∫ x : ι → E, f (x i) * h (x j) ∂(Measure.pi fun _ => ρ) = (∫ y, f y ∂ρ) * (∫ y, h y ∂ρ) := by
  have H := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : ι => ρ)
    (fun l => if l = i then f else if l = j then h else fun _ => 1)
  have h1 : ∀ x : ι → E,
      ∏ l, (if l = i then f else if l = j then h else fun _ => (1 : ℝ)) (x l) =
        f (x i) * h (x j) := by
    intro x
    rw [Fintype.prod_eq_mul i j hij]
    · simp [hij.symm]
    · rintro l ⟨hl1, hl2⟩; simp [hl1, hl2]
  have h2 : ∏ l, ∫ y, (if l = i then f else if l = j then h else fun _ => (1 : ℝ)) y ∂ρ =
      (∫ y, f y ∂ρ) * (∫ y, h y ∂ρ) := by
    rw [Fintype.prod_eq_mul i j hij]
    · simp [hij.symm]
    · rintro l ⟨hl1, hl2⟩; simp [hl1, hl2]
  simp only [h1, h2] at H
  exact H

end PiInt

lemma gauss_mean (v : ℝ≥0) : ∫ x, x ∂(gaussianReal 0 v) = 0 := integral_id_gaussianReal

lemma gauss_sq (v : ℝ≥0) : ∫ x, x * x ∂(gaussianReal 0 v) = v := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simp only [integral_id_gaussianReal, sub_zero] at h
  rw [← h]
  congr 1
  ext x
  ring

lemma expand {R : Type*} [CommSemiring R] {D : ℕ} : ∀ (m : ℕ)
    (A : Fin m → Matrix (Fin D) (Fin D) R) (u w : Fin D → R),
    (u ᵥ* (List.ofFn A).prod) ⬝ᵥ w =
      ∑ s : Fin (m + 1) → Fin D,
        u (s 0) * (∏ i : Fin m, A i (s i.castSucc) (s i.succ)) * w (s (Fin.last m))
  | 0, A, u, w => by
      rw [← (Equiv.funUnique (Fin 1) (Fin D)).symm.sum_comp]
      simp [dotProduct]
  | m + 1, A, u, w => by
      rw [List.ofFn_succ, List.prod_cons, ← Matrix.vecMul_vecMul]
      rw [expand m (fun i => A i.succ) (u ᵥ* A 0) w]
      conv_rhs => rw [← (Fin.consEquiv (fun _ => Fin D)).sum_comp, Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.prod_univ_succ, Fin.castSucc_zero]
      simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
      have h1 : (Fin.cons a t : Fin (m + 2) → Fin D) (0 : Fin (m + 1)).succ = t 0 :=
        Fin.cons_succ _ _ _
      have h2 : ∀ i : Fin m, (Fin.cons a t : Fin (m + 2) → Fin D) i.succ.castSucc =
          t i.castSucc := by
        intro i; rw [← Fin.succ_castSucc]; exact Fin.cons_succ _ _ _
      have h3 : (Fin.cons a t : Fin (m + 2) → Fin D) (Fin.last (m + 1)) = t (Fin.last m) := by
        rw [← Fin.succ_last]; exact Fin.cons_succ _ _ _
      simp only [h1, h2, h3, Fin.cons_succ]
      ring

lemma sum_b0 (D : ℕ) (hD : 1 ≤ D) : ∑ a : Fin D, b0 (R := ℝ) D a = 1 := by
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  simp [b0]

lemma count (k' D : ℕ) (hD : 1 ≤ D) :
    ∑ s : Fin (k' + 2) → Fin D, b0 (R := ℝ) D (s 0) * b0 D (s (Fin.last (k' + 1))) =
      (D : ℝ) ^ k' := by
  classical
  let w : Fin (k' + 2) → Fin D → ℝ := fun j a =>
    if j = 0 then b0 D a else if j = Fin.last (k' + 1) then b0 D a else 1
  have h0l : (0 : Fin (k' + 2)) ≠ Fin.last (k' + 1) := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hprod : ∀ s : Fin (k' + 2) → Fin D,
      b0 (R := ℝ) D (s 0) * b0 D (s (Fin.last (k' + 1))) = ∏ j, w j (s j) := by
    intro s
    rw [Fintype.prod_eq_mul 0 (Fin.last (k' + 1)) h0l]
    · simp [w, h0l.symm]
    · rintro j ⟨hj1, hj2⟩; simp [w, hj1, hj2]
  simp_rw [hprod]
  rw [← Fintype.prod_sum]
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  have hw0 : ∑ a, w 0 a = 1 := by simp [w, sum_b0 D hD]
  have hwl : ∑ a, w (Fin.last k').succ a = 1 := by
    simp [w, Fin.succ_last, sum_b0 D hD]
  have hwi : ∀ i : Fin k', ∑ a, w i.castSucc.succ a = D := by
    intro i
    have hne0 : i.castSucc.succ ≠ 0 := Fin.succ_ne_zero _
    have hnel : i.castSucc.succ ≠ Fin.last (k' + 1) := by
      rw [← Fin.succ_last]
      intro h
      exact (Fin.castSucc_lt_last i).ne (Fin.succ_injective _ h)
    simp [w, hne0, hnel]
  rw [hw0, hwl]
  simp only [hwi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring


/-! ## The matrix law -/

noncomputable abbrev ν3 (D : ℕ) : Measure (Fin D → ℝ) :=
  Measure.pi fun _ : Fin D => gaussianReal 0 (D : ℝ≥0)⁻¹
noncomputable abbrev ν2 (D : ℕ) : Measure (Fin D → Fin D → ℝ) := Measure.pi fun _ : Fin D => ν3 D
noncomputable abbrev ν1 (n D : ℕ) : Measure (Fin n → Fin D → Fin D → ℝ) :=
  Measure.pi fun _ : Fin n => ν2 D

instance matLaw_prob (n k D : ℕ) : IsProbabilityMeasure (matLaw n k D) := by
  unfold matLaw; infer_instance

instance vecLaw_prob (n k : ℕ) : IsProbabilityMeasure (vecLaw n k) := by
  unfold vecLaw; infer_instance

lemma matLaw_eq (n k D : ℕ) : matLaw n k D = Measure.pi fun _ : Fin k => ν1 n D := rfl

lemma matEntry_mul (n D : ℕ) (v v' : Fin n) (a a' b b' : Fin D) :
    ∫ m, m v a a' * m v' b b' ∂(ν1 n D) =
      if v = v' ∧ a = b ∧ a' = b' then ((D : ℝ))⁻¹ else 0 := by
  have hrow : ∀ c : Fin D, ∫ r, r c ∂(ν3 D) = 0 := fun c =>
    (int_one _ c (fun t : ℝ => t)).trans (gauss_mean _)
  have hmat : ∀ c c' : Fin D, ∫ x, x c c' ∂(ν2 D) = 0 := fun c c' =>
    (int_one _ c (fun r : Fin D → ℝ => r c')).trans (hrow c')
  by_cases hv : v = v'
  · subst hv
    rw [show (∫ m, m v a a' * m v b b' ∂(ν1 n D)) = ∫ x, x a a' * x b b' ∂(ν2 D) from
      int_one _ v (fun x : Fin D → Fin D → ℝ => x a a' * x b b')]
    by_cases ha : a = b
    · subst ha
      rw [show (∫ x, x a a' * x a b' ∂(ν2 D)) = ∫ r, r a' * r b' ∂(ν3 D) from
        int_one _ a (fun r : Fin D → ℝ => r a' * r b')]
      by_cases ha' : a' = b'
      · subst ha'
        rw [show (∫ r, r a' * r a' ∂(ν3 D)) = ∫ t, t * t ∂(gaussianReal 0 (D : ℝ≥0)⁻¹) from
          int_one _ a' (fun t : ℝ => t * t), gauss_sq]
        simp
      · rw [show (∫ r, r a' * r b' ∂(ν3 D)) = (∫ t, t ∂(gaussianReal 0 (D : ℝ≥0)⁻¹)) *
            (∫ t, t ∂(gaussianReal 0 (D : ℝ≥0)⁻¹)) from int_two _ ha' (fun t : ℝ => t) (fun t : ℝ => t),
          gauss_mean]
        simp [ha']
    · rw [show (∫ x, x a a' * x b b' ∂(ν2 D)) = (∫ r, r a' ∂(ν3 D)) * (∫ r, r b' ∂(ν3 D)) from
        int_two _ ha (fun r : Fin D → ℝ => r a') (fun r : Fin D → ℝ => r b'), hrow]
      simp [ha]
  · rw [show (∫ m, m v a a' * m v' b b' ∂(ν1 n D)) =
        (∫ x, x a a' ∂(ν2 D)) * (∫ x, x b b' ∂(ν2 D)) from
      int_two _ hv (fun x : Fin D → Fin D → ℝ => x a a') (fun x : Fin D → Fin D → ℝ => x b b'), hmat]
    simp [hv]

lemma AM_mat (n k D : ℕ) (i : Fin k) (v : Fin n) (a b : Fin D) :
    AM (matLaw n k D) (fun M => M i v a b) :=
  AM.comp_eval (ν := fun _ : Fin k => ν1 n D) i
    (h := fun x : Fin n → Fin D → Fin D → ℝ => x v a b)
    (AM.comp_eval (ν := fun _ : Fin n => ν2 D) v (h := fun x : Fin D → Fin D → ℝ => x a b)
      (AM.comp_eval (ν := fun _ : Fin D => ν3 D) a (h := fun r : Fin D → ℝ => r b)
        (AM.comp_eval (ν := fun _ : Fin D => gaussianReal 0 (D : ℝ≥0)⁻¹) b (h := fun t : ℝ => t)
          (AM.gauss 0 _))))

lemma pathEntry_eq {n k D : ℕ} (M : MatSample n k D) (P : Fin k → Fin n) :
    pathEntry M P = ∑ s : Fin (k + 1) → Fin D,
      b0 D (s 0) * (∏ i : Fin k, M i (P i) (s i.castSucc) (s i.succ)) * b0 D (s (Fin.last k)) := by
  have h : pathEntry M P =
      (b0 D ᵥ* (List.ofFn fun i : Fin k => Matrix.of (M i (P i))).prod) ⬝ᵥ b0 D := rfl
  rw [h, expand]
  rfl

lemma pe_mul_pe {n k D : ℕ} (M : MatSample n k D) (P Q : Fin k → Fin n) :
    pathEntry M P * pathEntry M Q = ∑ s : Fin (k + 1) → Fin D, ∑ t : Fin (k + 1) → Fin D,
      (b0 D (s 0) * b0 D (s (Fin.last k)) * (b0 D (t 0) * b0 D (t (Fin.last k)))) *
        ∏ i : Fin k, (M i (P i) (s i.castSucc) (s i.succ) * M i (Q i) (t i.castSucc) (t i.succ)) := by
  rw [pathEntry_eq, pathEntry_eq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

lemma b0_mul_self (D : ℕ) (a : Fin D) : b0 (R := ℝ) D a * b0 D a = b0 D a := by
  unfold b0; split_ifs <;> simp

lemma int_chi (n k D : ℕ) (hk : 1 ≤ k) (hD : 1 ≤ D) (P Q : Fin k → Fin n) :
    ∫ M, chi M P * chi M Q ∂(matLaw n k D) = if P = Q then 1 else 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hchi : ∀ M : MatSample n (k' + 1) D,
      chi M P * chi M Q = (D : ℝ) * (pathEntry M P * pathEntry M Q) := by
    intro M
    unfold chi
    rw [show √(D : ℝ) * pathEntry M P * (√(D : ℝ) * pathEntry M Q) =
      (√(D : ℝ) * √(D : ℝ)) * (pathEntry M P * pathEntry M Q) by ring,
      Real.mul_self_sqrt (Nat.cast_nonneg D)]
  simp_rw [hchi, pe_mul_pe]
  have hint : ∀ (s t : Fin (k' + 2) → Fin D), Integrable (fun M : MatSample n (k' + 1) D =>
      (b0 D (s 0) * b0 D (s (Fin.last (k' + 1))) * (b0 D (t 0) * b0 D (t (Fin.last (k' + 1))))) *
        ∏ i : Fin (k' + 1), (M i (P i) (s i.castSucc) (s i.succ) *
          M i (Q i) (t i.castSucc) (t i.succ))) (matLaw n (k' + 1) D) := by
    intro s t
    refine AM.integrable ?_
    refine (AM.const _).mul (AM.prod _ fun i _ => ?_)
    exact (AM_mat n _ D i (P i) _ _).mul (AM_mat n _ D i (Q i) _ _)
  have hprod : ∀ (s t : Fin (k' + 2) → Fin D), ∫ M : MatSample n (k' + 1) D,
      ∏ i : Fin (k' + 1), (M i (P i) (s i.castSucc) (s i.succ) *
        M i (Q i) (t i.castSucc) (t i.succ)) ∂(matLaw n (k' + 1) D) =
      ∏ i : Fin (k' + 1), (if P i = Q i ∧ s i.castSucc = t i.castSucc ∧ s i.succ = t i.succ
        then ((D : ℝ))⁻¹ else 0) := by
    intro s t
    rw [matLaw_eq, integral_fintype_prod_eq_prod (𝕜 := ℝ)
      (f := fun i (m : Fin n → Fin D → Fin D → ℝ) =>
        m (P i) (s i.castSucc) (s i.succ) * m (Q i) (t i.castSucc) (t i.succ))]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact matEntry_mul n D _ _ _ _ _ _
  have h2 : ∀ s : Fin (k' + 2) → Fin D, ∫ M : MatSample n (k' + 1) D,
      ∑ t : Fin (k' + 2) → Fin D,
      (b0 D (s 0) * b0 D (s (Fin.last (k' + 1))) * (b0 D (t 0) * b0 D (t (Fin.last (k' + 1))))) *
        ∏ i : Fin (k' + 1), (M i (P i) (s i.castSucc) (s i.succ) *
          M i (Q i) (t i.castSucc) (t i.succ)) ∂(matLaw n (k' + 1) D) =
      ∑ t : Fin (k' + 2) → Fin D,
      (b0 D (s 0) * b0 D (s (Fin.last (k' + 1))) * (b0 D (t 0) * b0 D (t (Fin.last (k' + 1))))) *
        ∏ i : Fin (k' + 1), (if P i = Q i ∧ s i.castSucc = t i.castSucc ∧ s i.succ = t i.succ
          then ((D : ℝ))⁻¹ else 0) := by
    intro s
    rw [integral_finsetSum _ fun t _ => hint s t]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [integral_const_mul, hprod]
  rw [integral_const_mul, integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => hint s t]
  rw [Finset.sum_congr rfl fun s _ => h2 s]
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with hPQ
  · subst hPQ
    have hfac : ∀ s t : Fin (k' + 2) → Fin D,
        (∏ i : Fin (k' + 1), (if s i.castSucc = t i.castSucc ∧ s i.succ = t i.succ
          then ((D : ℝ))⁻¹ else 0)) = if s = t then ((D : ℝ)⁻¹) ^ (k' + 1) else 0 := by
      intro s t
      by_cases hst : s = t
      · subst hst; simp [Finset.prod_const]
      · rw [if_neg hst]
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hst
        rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
        · exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (by tauto))
        · refine Finset.prod_eq_zero (Finset.mem_univ (Fin.last k')) (if_neg ?_)
          rintro ⟨-, h⟩
          exact hj (by simpa [Fin.succ_last] using h)
    simp only [true_and, hfac, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hc : ∀ s : Fin (k' + 2) → Fin D,
        b0 (R := ℝ) D (s 0) * b0 D (s (Fin.last (k' + 1))) *
          (b0 D (s 0) * b0 D (s (Fin.last (k' + 1)))) =
        b0 D (s 0) * b0 D (s (Fin.last (k' + 1))) := by
      intro s; rw [mul_mul_mul_comm, b0_mul_self, b0_mul_self]
    simp_rw [hc]
    rw [← Finset.sum_mul, count k' D hD, inv_pow, ← mul_assoc, ← pow_succ',
      mul_inv_cancel₀ (pow_ne_zero _ hD0)]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hPQ
    have hz : ∀ s t : Fin (k' + 2) → Fin D,
        (∏ i : Fin (k' + 1), (if P i = Q i ∧ s i.castSucc = t i.castSucc ∧ s i.succ = t i.succ
          then ((D : ℝ))⁻¹ else 0)) = 0 := fun s t =>
      Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg (fun h => hi₀ h.1))
    simp [hz]

/-! ## The vector law and determinants -/

lemma AM_vec (n k : ℕ) (v : Fin n) (r : Fin k) : AM (vecLaw n k) (fun g => g v r) :=
  AM.comp_eval (ν := fun _ : Fin n => Measure.pi fun _ : Fin k => gaussianReal 0 1) v
    (h := fun x : Fin k → ℝ => x r)
    (AM.comp_eval (ν := fun _ : Fin k => gaussianReal 0 1) r (h := fun t : ℝ => t) (AM.gauss 0 1))

lemma Delta_eq {n k : ℕ} (g : VecSample n k) (P : Fin k → Fin n) :
    Delta g P = ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, g (P i) (σ i) := by
  unfold Delta
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  simp [Matrix.of_apply]

lemma AM_Delta {n k : ℕ} (P : Fin k → Fin n) : AM (vecLaw n k) (fun g => Delta g P) := by
  simp_rw [Delta_eq]
  exact AM.sum _ fun σ _ => (AM.const _).mul (AM.prod _ fun i _ => AM_vec n k (P i) (σ i))

lemma AM_chi {n k D : ℕ} (P : Fin k → Fin n) : AM (matLaw n k D) (fun M => chi M P) := by
  unfold chi
  simp_rw [pathEntry_eq]
  exact (AM.const _).mul (AM.sum _ fun s _ => ((AM.const _).mul
    (AM.prod _ fun i _ => AM_mat n k D i (P i) _ _)).mul (AM.const _))

lemma int_mono (n k : ℕ) (P : Fin k → Fin n) (hP : Function.Injective P) (σ τ : Fin k → Fin k) :
    ∫ g, ∏ i, (g (P i) (σ i) * g (P i) (τ i)) ∂(vecLaw n k) =
      ∏ i, (if σ i = τ i then (1 : ℝ) else 0) := by
  classical
  let F : Fin n → (Fin k → ℝ) → ℝ := fun v y =>
    ∏ i ∈ Finset.univ.filter (fun i => P i = v), (y (σ i) * y (τ i))
  have hreg : ∀ g : VecSample n k, ∏ i, (g (P i) (σ i) * g (P i) (τ i)) = ∏ v, F v (g v) := by
    intro g
    rw [← Finset.prod_fiberwise Finset.univ P]
    refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  have step : ∫ g, ∏ i, (g (P i) (σ i) * g (P i) (τ i)) ∂(vecLaw n k) =
      ∏ v, ∫ y, F v y ∂(Measure.pi fun _ : Fin k => gaussianReal 0 1) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hreg)]
    exact integral_fintype_prod_eq_prod (𝕜 := ℝ) F
  rw [step]
  rw [← Finset.prod_fiberwise Finset.univ P (fun i => if σ i = τ i then (1 : ℝ) else 0)]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [F]
  rcases Finset.eq_empty_or_nonempty (Finset.univ.filter fun i => P i = v) with hS | ⟨i₀, hi₀⟩
  · rw [hS]; simp
  · have hS : Finset.univ.filter (fun i => P i = v) = {i₀} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨hi₀, fun j hj => hP ?_⟩
      rw [(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hi₀).2]
    rw [hS]
    simp only [Finset.prod_singleton]
    by_cases hst : σ i₀ = τ i₀
    · rw [hst, if_pos rfl]
      rw [show (∫ y : Fin k → ℝ, y (τ i₀) * y (τ i₀) ∂(Measure.pi fun _ : Fin k => gaussianReal 0 1))
        = ∫ t, t * t ∂(gaussianReal 0 1) from int_one _ (τ i₀) (fun t : ℝ => t * t), gauss_sq]
      simp
    · rw [if_neg hst]
      rw [show (∫ y : Fin k → ℝ, y (σ i₀) * y (τ i₀) ∂(Measure.pi fun _ : Fin k => gaussianReal 0 1))
        = (∫ t, t ∂(gaussianReal 0 1)) * (∫ t, t ∂(gaussianReal 0 1)) from
        int_two _ hst (fun t : ℝ => t) (fun t : ℝ => t), gauss_mean]
      simp

lemma int_Delta_sq (n k : ℕ) (P : Fin k → Fin n) (hP : Function.Injective P) :
    ∫ g, Delta g P ^ 2 ∂(vecLaw n k) = (Nat.factorial k : ℝ) := by
  have hexp : ∀ g : VecSample n k, Delta g P ^ 2 = ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
      (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
        ∏ i, (g (P i) (σ i) * g (P i) (τ i)) := by
    intro g
    rw [Delta_eq, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hexp]
  have hint : ∀ σ τ : Equiv.Perm (Fin k), Integrable (fun g : VecSample n k =>
      (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
        ∏ i, (g (P i) (σ i) * g (P i) (τ i))) (vecLaw n k) := by
    intro σ τ
    exact ((AM.const _).mul (AM.prod _ fun i _ =>
      (AM_vec n k (P i) (σ i)).mul (AM_vec n k (P i) (τ i)))).integrable
  rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => hint σ τ]
  have h1 : ∀ σ : Equiv.Perm (Fin k), ∫ g, ∑ τ : Equiv.Perm (Fin k),
      (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
        ∏ i, (g (P i) (σ i) * g (P i) (τ i)) ∂(vecLaw n k) = 1 := by
    intro σ
    rw [integral_finsetSum _ fun τ _ => hint σ τ]
    have h2 : ∀ τ : Equiv.Perm (Fin k), ∫ g, (((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((Equiv.Perm.sign τ : ℤ) : ℝ)) * ∏ i, (g (P i) (σ i) * g (P i) (τ i)) ∂(vecLaw n k) =
        if σ = τ then 1 else 0 := by
      intro τ
      rw [integral_const_mul, int_mono n k P hP σ τ, Finset.prod_boole]
      by_cases hστ : σ = τ
      · subst hστ
        simp only [Finset.mem_univ, implies_true, if_true]
        rw [mul_one, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
        simp
      · have : ¬ ∀ i ∈ Finset.univ, σ i = τ i := fun h =>
          hστ (Equiv.ext fun i => h i (Finset.mem_univ i))
        rw [if_neg this, if_neg hστ, mul_zero]
    simp_rw [h2]
    simp
  rw [Finset.sum_congr rfl fun σ _ => h1 σ]
  simp [Fintype.card_perm]

end P2M_0d33c8ab

open P2M_0d33c8ab in
theorem solution (n : ℕ) (E : Finset (Fin n × Fin n)) (k D : ℕ) (hk : 1 ≤ k) (hD : 1 ≤ D) :
    ∫ ω, Z n E k D ω ^ 2 ∂(jointLaw n k D) = (N n E k : ℝ) * (Nat.factorial k : ℝ) ∧
      ∫ ω, Y n E k D ω ∂(jointLaw n k D) = (N n E k : ℝ) := by
  have key : ∫ ω, Z n E k D ω ^ 2 ∂(jointLaw n k D) = (N n E k : ℝ) * (Nat.factorial k : ℝ) := by
    have hZ : ∀ ω : VecSample n k × MatSample n k D, Z n E k D ω ^ 2 =
        ∑ P ∈ paths n E k, ∑ Q ∈ paths n E k,
          (Delta ω.1 P * Delta ω.1 Q) * (chi ω.2 P * chi ω.2 Q) := by
      intro ω
      unfold Z
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
      ring
    simp_rw [hZ]
    have hint : ∀ P Q : Fin k → Fin n, Integrable (fun ω : VecSample n k × MatSample n k D =>
        (Delta ω.1 P * Delta ω.1 Q) * (chi ω.2 P * chi ω.2 Q)) (jointLaw n k D) := by
      intro P Q
      exact Integrable.mul_prod ((AM_Delta P).mul (AM_Delta Q)).integrable
        ((AM_chi P).mul (AM_chi Q)).integrable
    rw [integral_finsetSum _ fun P _ => integrable_finsetSum _ fun Q _ => hint P Q]
    have h1 : ∀ P ∈ paths n E k, ∫ ω, ∑ Q ∈ paths n E k,
        (Delta ω.1 P * Delta ω.1 Q) * (chi ω.2 P * chi ω.2 Q) ∂(jointLaw n k D) =
        (Nat.factorial k : ℝ) := by
      intro P hP
      rw [integral_finsetSum _ fun Q _ => hint P Q]
      have h2 : ∀ Q : Fin k → Fin n, ∫ ω, (Delta ω.1 P * Delta ω.1 Q) * (chi ω.2 P * chi ω.2 Q)
          ∂(jointLaw n k D) = (∫ g, Delta g P * Delta g Q ∂(vecLaw n k)) *
            (if P = Q then 1 else 0) := by
        intro Q
        unfold jointLaw
        rw [integral_prod_mul (fun g : VecSample n k => Delta g P * Delta g Q)
          (fun M : MatSample n k D => chi M P * chi M Q), int_chi n k D hk hD P Q]
      simp_rw [h2, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq (paths n E k) P, if_pos hP]
      have hinj : Function.Injective P := (Finset.mem_filter.mp hP).2.1
      simp_rw [← sq]
      exact int_Delta_sq n k P hinj
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    rfl
  refine ⟨key, ?_⟩
  unfold Y
  rw [integral_div, key]
  have : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp
