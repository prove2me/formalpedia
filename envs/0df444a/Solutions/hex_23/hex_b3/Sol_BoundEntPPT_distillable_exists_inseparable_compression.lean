-- Prove2me | solution 1 for BoundEntPPT.distillable_exists_inseparable_compression
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:05:54.063922+00:00
-- url     : https://prove2.me/submissions/014511c4-5d6a-427e-848b-9c30e5be0c6e

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_e3.hex_b0.Def_QAlgorithms_Defs_BipartiteSeparability
import Definitions.hex_f7.hex_17.Def_QAlgorithms_Papers_Independent_Information100_P04
import Definitions.hex_44.hex_2c.Def_BoundEntPPT_IsDistillable
open scoped Matrix ComplexOrder


namespace BoundEntPPT
open QAlgorithms.Papers.Independent.Information100.P04

lemma gamma_copies {A B : Type*} (X : Matrix (A × B) (A × B) ℂ) (n : ℕ) :
    gamma (copies X n) = copies (gamma X) n := rfl

lemma copies_psd {A B : Type*} [Fintype A] [Fintype B] (X : Matrix (A × B) (A × B) ℂ)
    (hX : X.PosSemidef) (n : ℕ) : (copies X n).PosSemidef := by
  induction n with
  | zero =>
    have : copies X 0 = 1 := by
      ext i j; simp [copies, Matrix.one_apply, Subsingleton.elim i j]
    rw [this]; exact Matrix.PosSemidef.one
  | succ n ih =>
    let e : ((Fin (n+1) → A) × (Fin (n+1) → B)) → (A × B) × ((Fin n → A) × (Fin n → B)) :=
      fun i => ((i.1 0, i.2 0), (Fin.tail i.1, Fin.tail i.2))
    have h := (hX.kronecker ih).submatrix e
    have heq : copies X (n+1) =
        (Matrix.kroneckerMap (fun x y : ℂ => x * y) X (copies X n)).submatrix e e := by
      ext i j
      simp [copies, Fin.prod_univ_succ, e, Matrix.kroneckerMap_apply, Fin.tail]
    rw [heq]; exact h

lemma gamma_sum {A B ι : Type*} [Fintype ι] (f : ι → Matrix (A × B) (A × B) ℂ) :
    gamma (∑ i, f i) = ∑ i, gamma (f i) := by
  ext i j; simp [gamma, Matrix.sum_apply]

lemma gamma_conj {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (A : Matrix K I ℂ) (B : Matrix L J ℂ) (X : Matrix (I × J) (I × J) ℂ) :
    gamma (Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ) =
      Matrix.kronecker A (B.map (starRingEnd ℂ)) * gamma X *
        (Matrix.kronecker A (B.map (starRingEnd ℂ)))ᴴ := by
  ext ⟨k, l⟩ ⟨k', l'⟩
  simp only [gamma, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Matrix.map_apply, Complex.star_def, map_mul, Complex.conj_conj, Finset.sum_mul, Finset.mul_sum, Matrix.kronecker]
  refine Finset.sum_congr rfl fun a' _ => ?_
  conv_lhs => rw [Finset.sum_comm]; enter [2, a]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun b' _ => ?_
  ring

theorem localOutput_ppt' {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] (ρ : Matrix (I × J) (I × J) ℂ)
    (hT : (gamma ρ).PosSemidef)
    (N : ℕ) {m : ℕ} (A : Fin m → Matrix K (Fin N → I) ℂ) (B : Fin m → Matrix L (Fin N → J) ℂ) :
    (gamma (localOutput ρ N A B)).PosSemidef := by
  unfold localOutput
  rw [gamma_sum]
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  rw [gamma_conj, gamma_copies]
  exact (copies_psd _ hT N).mul_mul_conjTranspose_same _

lemma sing_entries : 
   (QAlgorithms.Papers.Independent.Dependency50.P42.singletState : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
     Matrix.of fun p q => if p = q then (if p = (0,1) ∨ p = (1,0) then 1/2 else 0) else
       if (p = (0,1) ∧ q = (1,0)) ∨ (p = (1,0) ∧ q = (0,1)) then -1/2 else 0 := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hc2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [QAlgorithms.Papers.Independent.Dependency50.P42.singletState,
    QAlgorithms.Papers.Independent.Dependency50.P42.singletVector, QAlgorithms.pureDensity,
    Matrix.of_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [Complex.conj_ofReal]
  all_goals (rw [hc2]; first | linear_combination (1/4 : ℂ) * hs | linear_combination (-1/4 : ℂ) * hs)

lemma fid_bound (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hσ : (gamma σ).PosSemidef) :
    (QAlgorithms.Papers.Independent.Dependency50.P42.singletState * σ).trace.re ≤
      (1/2) * σ.trace.re := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hσ).2
    ((Pi.single ((0:Fin 2),(0:Fin 2)) (1:ℂ) + Pi.single ((1:Fin 2),(1:Fin 2)) (1:ℂ) : (Fin 2 × Fin 2) → ℂ))
  simp [dotProduct, Matrix.mulVec, gamma, Fintype.sum_prod_type, Fin.sum_univ_two,
    Pi.single_apply, mul_add, add_mul] at h
  rw [sing_entries]
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h' := (Complex.nonneg_iff.1 h).1
  simp at h'
  linarith

end BoundEntPPT

namespace BoundEntPPT
open QAlgorithms.Papers.Independent.Information100.P04

lemma sep_gamma_psd {I J : Type*} [Fintype I] [Fintype J] (X : Matrix (I × J) (I × J) ℂ)
    (h : QAlgorithms.Entanglement.IsSeparablePositive X) : (gamma X).PosSemidef := by
  obtain ⟨q, w, A, B, hw, hAB, rfl⟩ := h
  rw [gamma_sum]
  refine Matrix.posSemidef_sum _ fun j _ => ?_
  have : gamma ((w j : ℂ) • Matrix.kronecker (A j) (B j)) =
      (w j : ℂ) • Matrix.kroneckerMap (fun x y : ℂ => x * y) (A j) (B j)ᵀ := by
    ext p r; simp [gamma, Matrix.kroneckerMap_apply]
  rw [this]
  exact ((hAB j).1.1.kronecker (hAB j).2.1.transpose).smul (Complex.zero_le_real.2 (hw j))

end BoundEntPPT
namespace BoundEntPPT
open QAlgorithms.Entanglement

lemma sep_zero {I J : Type*} [Fintype I] [Fintype J] :
    IsSeparablePositive (0 : Matrix (I × J) (I × J) ℂ) := by
  refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ?_, ?_, ?_⟩
  · intro j; exact Fin.elim0 j
  · intro j; exact Fin.elim0 j
  · simp

lemma sep_add {I J : Type*} [Fintype I] [Fintype J] {X Y : Matrix (I × J) (I × J) ℂ}
    (hX : IsSeparablePositive X) (hY : IsSeparablePositive Y) : IsSeparablePositive (X + Y) := by
  obtain ⟨q1, w1, A1, B1, hw1, hd1, rfl⟩ := hX
  obtain ⟨q2, w2, A2, B2, hw2, hd2, rfl⟩ := hY
  refine ⟨q1 + q2, Fin.append w1 w2, Fin.append A1 A2, Fin.append B1 B2, ?_, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [hw1, hw2]
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [hd1, hd2]
  · rw [Fin.sum_univ_add]; simp

lemma sep_sum {I J : Type*} [Fintype I] [Fintype J] :
    ∀ {m : ℕ} (f : Fin m → Matrix (I × J) (I × J) ℂ), (∀ i, IsSeparablePositive (f i)) →
      IsSeparablePositive (∑ i, f i) := by
  intro m
  induction m with
  | zero => intro f _; simpa using sep_zero
  | succ n ih =>
    intro f hf
    rw [Fin.sum_univ_castSucc]
    exact sep_add (ih _ fun i => hf _) (hf _)

lemma psd_smul_density (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.PosSemidef) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ d : Matrix (Fin 2) (Fin 2) ℂ, QAlgorithms.IsDensityMatrix d ∧
      M = (t : ℂ) • d := by
  have hnn : 0 ≤ M.trace := hM.trace_nonneg
  have him : M.trace.im = 0 := ((Complex.nonneg_iff.1 hnn).2).symm
  have hre : 0 ≤ M.trace.re := (Complex.nonneg_iff.1 hnn).1
  have hMt : M.trace = (M.trace.re : ℂ) := Complex.ext (by simp) (by simp [him])
  by_cases h0 : M.trace.re = 0
  · have : M.trace = 0 := by rw [hMt, h0]; simp
    have hM0 : M = 0 := (hM.trace_eq_zero_iff).1 this
    refine ⟨0, le_refl _, Matrix.vecMulVec (Pi.single 0 1) (star (Pi.single (0 : Fin 2) (1:ℂ))), ⟨?_, ?_⟩, ?_⟩
    · exact Matrix.posSemidef_vecMulVec_self_star _
    · simp [Matrix.trace, Matrix.vecMulVec_apply, Fin.sum_univ_two, Pi.single_apply]
    · simp [hM0]
  · have hpos : 0 < M.trace.re := lt_of_le_of_ne hre (Ne.symm h0)
    have hinv : (0:ℝ) ≤ (M.trace.re)⁻¹ := inv_nonneg.2 hre
    refine ⟨M.trace.re, hre, (((M.trace.re)⁻¹ : ℝ) : ℂ) • M, ⟨?_, ?_⟩, ?_⟩
    · exact hM.smul (Complex.zero_le_real.2 hinv)
    · rw [Matrix.trace_smul, hMt, smul_eq_mul, ← Complex.ofReal_mul]
      simp [h0]
    · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0]; simp

lemma sep_term (w : ℝ) (hw : 0 ≤ w) (M1 M2 : Matrix (Fin 2) (Fin 2) ℂ) (h1 : M1.PosSemidef)
    (h2 : M2.PosSemidef) :
    IsSeparablePositive ((w : ℂ) • Matrix.kronecker M1 M2) := by
  obtain ⟨t1, ht1, d1, hd1, rfl⟩ := psd_smul_density M1 h1
  obtain ⟨t2, ht2, d2, hd2, rfl⟩ := psd_smul_density M2 h2
  refine ⟨1, fun _ => w * t1 * t2, fun _ => d1, fun _ => d2, fun _ => by positivity,
    fun _ => ⟨hd1, hd2⟩, ?_⟩
  ext p r
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply]
  push_cast; ring

lemma sep_local {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix (Fin 2) I ℂ) (B : Matrix (Fin 2) J ℂ) (X : Matrix (I × J) (I × J) ℂ)
    (h : IsSeparablePositive X) :
    IsSeparablePositive (Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ) := by
  obtain ⟨q, w, A', B', hw, hd, rfl⟩ := h
  have : Matrix.kronecker A B * (∑ j, (w j : ℂ) • Matrix.kronecker (A' j) (B' j)) *
      (Matrix.kronecker A B)ᴴ = ∑ j, (w j : ℂ) •
        Matrix.kronecker (A * A' j * Aᴴ) (B * B' j * Bᴴ) := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.kronecker, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rw [this]
  exact sep_sum _ fun j => sep_term _ (hw j) _ _
    ((hd j).1.1.mul_mul_conjTranspose_same A) ((hd j).2.1.mul_mul_conjTranspose_same B)

lemma product_vec_sep (y : Fin 2 × Fin 2 → ℂ) (u w : Fin 2 → ℂ) (h : ∀ a b, y (a, b) = u a * w b) :
    IsSeparablePositive (Matrix.vecMulVec (fun p : Fin 2 × Fin 2 => y p) (star fun p : Fin 2 × Fin 2 => y p)) := by
  have : Matrix.vecMulVec (fun p : Fin 2 × Fin 2 => y p) (star fun p : Fin 2 × Fin 2 => y p) =
      ((1:ℝ) : ℂ) • Matrix.kronecker (Matrix.vecMulVec u (star u)) (Matrix.vecMulVec w (star w)) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [Matrix.vecMulVec_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, h]
    ring
  rw [this]
  exact sep_term _ zero_le_one _ _ (Matrix.posSemidef_vecMulVec_self_star _)
    (Matrix.posSemidef_vecMulVec_self_star _)

lemma bad_factor {I : Type*} [Fintype I] (A : Matrix (Fin 2) I ℂ) (c : Fin 2 → ℂ) (hc : c ≠ 0)
    (h : Aᴴ *ᵥ c = 0) : ∃ u : Fin 2 → ℂ, ∃ v : I → ℂ, ∀ a i, A a i = u a * v i := by
  set d : Fin 2 → ℂ := fun a => starRingEnd ℂ (c a) with hd
  have hd0 : d ≠ 0 := by
    intro h0; apply hc; ext a
    have := congrFun h0 a
    simpa [hd] using this
  have h' : ∀ i, d 0 * A 0 i + d 1 * A 1 i = 0 := by
    intro i
    have := congrFun h i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply] at this
    have := congrArg (starRingEnd ℂ) this
    simp at this
    simp only [hd]
    linear_combination this
  by_cases h1 : d 1 = 0
  · have h0 : d 0 ≠ 0 := by
      intro h0; apply hd0; ext a; fin_cases a <;> simp [h0, h1]
    refine ⟨![0, 1], A 1, fun a i => ?_⟩
    have := h' i
    rw [h1] at this
    have h2 : d 0 * A 0 i = 0 := by simpa using this
    have hA0 : A 0 i = 0 := (mul_eq_zero.1 h2).resolve_left h0
    fin_cases a <;> simp [hA0]
  · refine ⟨![1, -(d 0 / d 1)], A 0, fun a i => ?_⟩
    have := h' i
    have hA1 : A 1 i = -(d 0 / d 1) * A 0 i := by
      field_simp; linear_combination this
    fin_cases a <;> simp [hA1]

lemma bad_left_sep {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (X : Matrix (I × J) (I × J) ℂ) (hX : X.PosSemidef) (A : Matrix (Fin 2) I ℂ)
    (B : Matrix (Fin 2) J ℂ) (c : Fin 2 → ℂ) (hc : c ≠ 0) (h : Aᴴ *ᵥ c = 0) :
    IsSeparablePositive (Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ) := by
  obtain ⟨u, v, huv⟩ := bad_factor A c hc h
  obtain ⟨m, x, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hX
  have : Matrix.kronecker A B * (∑ k, Matrix.vecMulVec (x k) (star (x k))) *
      (Matrix.kronecker A B)ᴴ = ∑ k, Matrix.vecMulVec (Matrix.kronecker A B *ᵥ x k)
        (star (Matrix.kronecker A B *ᵥ x k)) := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]
  rw [this]
  refine sep_sum _ fun k => product_vec_sep _ u (fun b => ∑ i, ∑ j, v i * B b j * x k (i, j)) ?_
  intro a b
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, huv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma bad_right_sep {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (X : Matrix (I × J) (I × J) ℂ) (hX : X.PosSemidef) (A : Matrix (Fin 2) I ℂ)
    (B : Matrix (Fin 2) J ℂ) (c : Fin 2 → ℂ) (hc : c ≠ 0) (h : Bᴴ *ᵥ c = 0) :
    IsSeparablePositive (Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ) := by
  obtain ⟨u, v, huv⟩ := bad_factor B c hc h
  obtain ⟨m, x, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hX
  have : Matrix.kronecker A B * (∑ k, Matrix.vecMulVec (x k) (star (x k))) *
      (Matrix.kronecker A B)ᴴ = ∑ k, Matrix.vecMulVec (Matrix.kronecker A B *ᵥ x k)
        (star (Matrix.kronecker A B *ᵥ x k)) := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]
  rw [this]
  refine sep_sum _ fun k => product_vec_sep _ (fun a => ∑ i : I, ∑ j : J, A a i * v j * x k (i, j)) u ?_
  intro a b
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, huv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring


lemma exists_proj {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix (Fin 2) I ℂ)
    (hA : ∀ c : Fin 2 → ℂ, Aᴴ *ᵥ c = 0 → c = 0) :
    ∃ P : Matrix I I ℂ, P.IsHermitian ∧ P * P = P ∧ P.rank = 2 ∧ A * P = A := by
  set G : Matrix (Fin 2) (Fin 2) ℂ := A * Aᴴ with hG
  have hGh : G.IsHermitian := by
    simp [hG, Matrix.IsHermitian, Matrix.conjTranspose_mul]
  have hinj : Function.Injective G.mulVec := by
    have key : ∀ c : Fin 2 → ℂ, G *ᵥ c = 0 → c = 0 := by
      intro c hc'
      apply hA
      have h1 : star c ⬝ᵥ (G *ᵥ c) = 0 := by rw [hc']; simp
      have h2 : star c ⬝ᵥ (G *ᵥ c) = star (Aᴴ *ᵥ c) ⬝ᵥ (Aᴴ *ᵥ c) := by
        rw [hG, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
        simp
      rw [h2] at h1
      exact dotProduct_star_self_eq_zero.1 (by simpa [dotProduct_comm] using h1)
    intro c1 c2 h12
    have : G *ᵥ (c1 - c2) = 0 := by rw [Matrix.mulVec_sub, h12, sub_self]
    exact sub_eq_zero.1 (key _ this)
  have hU : IsUnit G := Matrix.mulVec_injective_iff_isUnit.1 hinj
  have hUd : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).1 hU
  have hGi : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv _ hUd
  have hiG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ hUd
  have hGinvh : (G⁻¹).IsHermitian := hGh.inv
  refine ⟨Aᴴ * G⁻¹ * A, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_mul, hGinvh.eq, Matrix.mul_assoc]
  · calc Aᴴ * G⁻¹ * A * (Aᴴ * G⁻¹ * A) = Aᴴ * G⁻¹ * (A * Aᴴ) * G⁻¹ * A := by
          simp only [Matrix.mul_assoc]
      _ = Aᴴ * G⁻¹ * A := by rw [← hG, Matrix.mul_assoc Aᴴ G⁻¹ G, hiG]; simp [Matrix.mul_assoc]
  · have hA2 : A * (Aᴴ * G⁻¹ * A) = A := by
      calc A * (Aᴴ * G⁻¹ * A) = (A * Aᴴ) * G⁻¹ * A := by simp only [Matrix.mul_assoc]
        _ = A := by rw [← hG, hGi]; simp
    have hle : (Aᴴ * G⁻¹ * A).rank ≤ 2 := by
      calc (Aᴴ * G⁻¹ * A).rank = (Aᴴ * (G⁻¹ * A)).rank := by rw [Matrix.mul_assoc]
        _ ≤ (G⁻¹ * A).rank := Matrix.rank_mul_le_right _ _
        _ ≤ Fintype.card (Fin 2) := Matrix.rank_le_card_height _
        _ = 2 := by simp
    have hG2 : G.rank = 2 := by
      rw [Matrix.rank_of_isUnit G hU]; simp
    have hge : 2 ≤ (Aᴴ * G⁻¹ * A).rank := by
      calc 2 = G.rank := hG2.symm
        _ ≤ A.rank := Matrix.rank_mul_le_left _ _
        _ = (A * (Aᴴ * G⁻¹ * A)).rank := by rw [hA2]
        _ ≤ (Aᴴ * G⁻¹ * A).rank := Matrix.rank_mul_le_right _ _
    omega
  · calc A * (Aᴴ * G⁻¹ * A) = (A * Aᴴ) * G⁻¹ * A := by simp only [Matrix.mul_assoc]
      _ = A := by rw [← hG, hGi]; simp


theorem compression_inseparable' {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (X : Matrix (I × J) (I × J) ℂ) (hX : X.PosSemidef)
    (A : Matrix (Fin 2) I ℂ) (B : Matrix (Fin 2) J ℂ)
    (h : ¬ QAlgorithms.Entanglement.IsSeparablePositive
      (Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ)) :
    ∃ PA : Matrix I I ℂ, ∃ PB : Matrix J J ℂ,
      (PA.IsHermitian ∧ PA * PA = PA ∧ PA.rank = 2) ∧
      (PB.IsHermitian ∧ PB * PB = PB ∧ PB.rank = 2) ∧
      A * PA = A ∧ B * PB = B ∧
      Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ =
        Matrix.kronecker A B * (Matrix.kronecker PA PB * X * Matrix.kronecker PA PB) *
          (Matrix.kronecker A B)ᴴ ∧
      ¬ QAlgorithms.Entanglement.IsSeparablePositive
        (Matrix.kronecker PA PB * X * Matrix.kronecker PA PB) := by
  have hA : ∀ c : Fin 2 → ℂ, Aᴴ *ᵥ c = 0 → c = 0 := by
    intro c hc
    by_contra hne
    exact h (bad_left_sep X hX A B c hne hc)
  have hB : ∀ c : Fin 2 → ℂ, Bᴴ *ᵥ c = 0 → c = 0 := by
    intro c hc
    by_contra hne
    exact h (bad_right_sep X hX A B c hne hc)
  obtain ⟨PA, hPAh, hPAi, hPAr, hAPA⟩ := exists_proj A hA
  obtain ⟨PB, hPBh, hPBi, hPBr, hBPB⟩ := exists_proj B hB
  have hKQ : Matrix.kronecker A B * Matrix.kronecker PA PB = Matrix.kronecker A B := by
    simp only [Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, hAPA, hBPB]
  have hQh : (Matrix.kronecker PA PB)ᴴ = Matrix.kronecker PA PB := by
    simp only [Matrix.kronecker]
    rw [Matrix.conjTranspose_kronecker, hPAh.eq, hPBh.eq]
  have heq : Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ =
      Matrix.kronecker A B * (Matrix.kronecker PA PB * X * Matrix.kronecker PA PB) *
        (Matrix.kronecker A B)ᴴ := by
    have h2 : (Matrix.kronecker A B)ᴴ = Matrix.kronecker PA PB * (Matrix.kronecker A B)ᴴ := by
      conv_lhs => rw [← hKQ]
      rw [Matrix.conjTranspose_mul, hQh]
    calc Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ
        = (Matrix.kronecker A B * Matrix.kronecker PA PB) * X *
            (Matrix.kronecker PA PB * (Matrix.kronecker A B)ᴴ) := by rw [hKQ, ← h2]
      _ = _ := by simp only [Matrix.mul_assoc]
  refine ⟨PA, PB, ⟨hPAh, hPAi, hPAr⟩, ⟨hPBh, hPBi, hPBr⟩, hAPA, hBPB, heq, fun hs => h ?_⟩
  rw [heq]
  exact sep_local A B _ hs

end BoundEntPPT

namespace BoundEntPPT
lemma exins {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (ρ : Matrix (I × J) (I × J) ℂ) (hD : IsDistillable ρ) :
    ∃ N m : ℕ, ∃ A : Fin m → Matrix (Fin 2) (Fin N → I) ℂ,
      ∃ B : Fin m → Matrix (Fin 2) (Fin N → J) ℂ,
        ¬ QAlgorithms.Entanglement.IsSeparablePositive (localOutput ρ N A B) := by
  obtain ⟨N, m, A, B, h0, h1⟩ := hD (1/4) (by norm_num)
  refine ⟨N, m, A, B, fun hs => ?_⟩
  have hb := fid_bound _ (sep_gamma_psd _ hs)
  linarith
end BoundEntPPT

open BoundEntPPT in
theorem solution {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (ρ : Matrix (I × J) (I × J) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (hD : IsDistillable ρ) :
    ∃ N : ℕ, ∃ PA : Matrix (Fin N → I) (Fin N → I) ℂ, ∃ PB : Matrix (Fin N → J) (Fin N → J) ℂ,
      (PA.IsHermitian ∧ PA * PA = PA ∧ PA.rank = 2) ∧
      (PB.IsHermitian ∧ PB * PB = PB ∧ PB.rank = 2) ∧
      ¬ QAlgorithms.Entanglement.IsSeparablePositive
        (Matrix.kronecker PA PB *
          QAlgorithms.Papers.Independent.Information100.P04.copies ρ N *
          Matrix.kronecker PA PB) := by
  obtain ⟨N, m, A, B, hns⟩ := exins ρ hD
  have : ∃ i, ¬ QAlgorithms.Entanglement.IsSeparablePositive
      (Matrix.kronecker (A i) (B i) *
        QAlgorithms.Papers.Independent.Information100.P04.copies ρ N *
        (Matrix.kronecker (A i) (B i))ᴴ) := by
    by_contra hall
    push_neg at hall
    exact hns (sep_sum _ hall)
  obtain ⟨i, hi⟩ := this
  obtain ⟨PA, PB, hA, hB, -, -, -, hn⟩ :=
    compression_inseparable' _ (copies_psd _ hρ.1 N) (A i) (B i) hi
  exact ⟨N, PA, PB, hA, hB, hn⟩
