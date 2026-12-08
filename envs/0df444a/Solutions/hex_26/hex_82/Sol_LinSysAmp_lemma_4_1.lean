-- Prove2me | solution 1 for LinSysAmp.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:14:28.094753+00:00
-- url     : https://prove2.me/submissions/41d58934-9370-49f7-b2f2-ac6f36a986cc

import Mathlib
import Definitions.hex_e8.hex_da.Def_LinSysAmp_MarkovNotions
import Definitions.hex_99.hex_30.Def_LinSysAmp_additiveWalk

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Matrix

namespace LS41
open LinSysAmp

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

local notation "Mt" => Matrix (Fin n) (Fin n) F

lemma ip_eq (C A : Mt) : trace (Cᵀ * A) = ∑ i, ∑ j, C i j * A i j := by
  simp only [trace, diag_apply, mul_apply, transpose_apply]
  rw [Finset.sum_comm]

lemma chi_add (ψ : AddChar F ℂ) (C A B : Mt) : chi ψ C (A + B) = chi ψ C A * chi ψ C B := by
  unfold chi
  rw [mul_add, trace_add, AddChar.map_add_eq_mul]

lemma chi_zero (ψ : AddChar F ℂ) (C : Mt) : chi ψ C 0 = 1 := by
  unfold chi
  rw [mul_zero, trace_zero, AddChar.map_zero_eq_one]

lemma chi_zero_left (ψ : AddChar F ℂ) (A : Mt) : chi ψ (0 : Mt) A = 1 := by
  unfold chi
  rw [transpose_zero, zero_mul, trace_zero, AddChar.map_zero_eq_one]

lemma chi_add_left (ψ : AddChar F ℂ) (C D A : Mt) :
    chi ψ (C + D) A = chi ψ C A * chi ψ D A := by
  unfold chi
  rw [transpose_add, add_mul, trace_add, AddChar.map_add_eq_mul]

lemma chi_neg (ψ : AddChar F ℂ) (C A : Mt) : chi ψ C (-A) = (starRingEnd ℂ) (chi ψ C A) := by
  unfold chi
  rw [mul_neg, trace_neg, AddChar.map_neg_eq_conj]

lemma chi_rank1 (ψ : AddChar F ℂ) (C : Mt) (u v : Fin n → F) :
    chi ψ C (vecMulVec u v) = ψ (u ⬝ᵥ (C *ᵥ v)) := by
  unfold chi
  rw [ip_eq]
  congr 1
  simp only [vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma card_F_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos

/-- orthogonality over vectors -/
lemma vec_orth (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (w : Fin n → F) :
    ∑ u : Fin n → F, ψ (u ⬝ᵥ w) = if w = 0 then ((Fintype.card F : ℂ)) ^ n else 0 := by
  split_ifs with h
  · subst h
    simp
  · let φ : AddChar (Fin n → F) ℂ :=
      { toFun := fun u => ψ (u ⬝ᵥ w)
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun u u' => by rw [add_dotProduct, AddChar.map_add_eq_mul] }
    have hφ : φ ≠ 1 := by
      obtain ⟨a, ha⟩ := AddChar.ne_one_iff.mp hψ
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h (funext hcon)
      refine AddChar.ne_one_iff.mpr ⟨Pi.single i (a / w i), ?_⟩
      show ψ (Pi.single i (a / w i) ⬝ᵥ w) ≠ 1
      rw [single_dotProduct, div_mul_cancel₀ _ hi]
      exact ha
    exact AddChar.sum_eq_zero_of_ne_one hφ

/-- size of the kernel -/
lemma ker_card (C : Mt) :
    (Finset.univ.filter fun v : Fin n → F => C *ᵥ v = 0).card * Fintype.card F ^ C.rank =
      Fintype.card F ^ n := by
  have h1 : (Finset.univ.filter fun v : Fin n → F => C *ᵥ v = 0).card =
      Nat.card (LinearMap.ker C.mulVecLin) :=
    (Nat.subtype_card _ (by simp [LinearMap.mem_ker])).symm
  have h2 := Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.ker C.mulVecLin)
  have h3 := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h3
  have h4 : C.rank = Module.finrank F (LinearMap.range C.mulVecLin) := rfl
  rw [h1, h2, h4, Nat.card_eq_fintype_card, ← pow_add, add_comm, h3]

lemma eigen (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (C A : Mt) :
    additiveWalk (chi ψ C) A = ((Fintype.card F : ℂ) ^ C.rank)⁻¹ * chi ψ C A := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold additiveWalk
  have h1 : ∑ u : Fin n → F, ∑ v : Fin n → F, chi ψ C (A + vecMulVec u v) =
      chi ψ C A * ((Fintype.card F : ℂ) ^ n *
        ((Finset.univ.filter fun v : Fin n → F => C *ᵥ v = 0).card : ℂ)) := by
    rw [Finset.sum_comm]
    simp only [chi_add, chi_rank1, ← Finset.mul_sum, vec_orth ψ hψ]
    congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h1]
  have h2 : (((Finset.univ.filter fun v : Fin n → F => C *ᵥ v = 0).card : ℂ)) *
      (Fintype.card F : ℂ) ^ C.rank = (Fintype.card F : ℂ) ^ n := by
    exact_mod_cast ker_card C
  have h3 : (Fintype.card F : ℂ) ^ (2 * n) = (Fintype.card F : ℂ) ^ n * (Fintype.card F : ℂ) ^ n := by
    rw [← pow_add]; congr 1; ring
  rw [h3, ← h2]
  have hc : ((Finset.univ.filter fun v : Fin n → F => C *ᵥ v = 0).card : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h2
    exact pow_ne_zero n hq h2.symm
  field_simp

/-- orthogonality over matrices -/
lemma mat_orth (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (X : Mt) :
    ∑ C : Mt, chi ψ C X = if X = 0 then (Fintype.card Mt : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp [chi_zero]
  · let φ : AddChar Mt ℂ :=
      { toFun := fun C => chi ψ C X
        map_zero_eq_one' := chi_zero_left ψ X
        map_add_eq_mul' := fun C D => chi_add_left ψ C D X }
    have hφ : φ ≠ 1 := by
      obtain ⟨a, ha⟩ := AddChar.ne_one_iff.mp hψ
      obtain ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h (Matrix.ext hcon)
      refine AddChar.ne_one_iff.mpr
        ⟨Matrix.of fun a' b' => if a' = i ∧ b' = j then a / X i j else 0, ?_⟩
      show chi ψ (Matrix.of fun a' b' => if a' = i ∧ b' = j then a / X i j else 0) X ≠ 1
      unfold chi
      rw [ip_eq]
      have : ∑ i', ∑ j', (Matrix.of fun a' b' => if a' = i ∧ b' = j then a / X i j else 0) i' j' *
          X i' j' = a := by
        simp only [Matrix.of_apply, ite_mul, zero_mul]
        rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
        · simp [div_mul_cancel₀ _ hij]
        · intro b _ hb; simp [hb]
        · simp
        · intro a' _ ha'; simp [ha']
        · simp
      rw [this]
      exact ha
    exact AddChar.sum_eq_zero_of_ne_one hφ

/-- the transform -/
noncomputable def fh (ψ : AddChar F ℂ) (f : Mt → ℝ) (C : Mt) : ℂ := ∑ A, (f A : ℂ) * chi ψ C A

lemma quad (ψ : AddChar F ℂ) (f : Mt → ℝ) (w : Mt → ℂ) (G : Mt → ℂ)
    (hG : ∀ D : Mt, ∑ C, w C * chi ψ C D = G D) :
    ∑ C, w C * (fh ψ f C * (starRingEnd ℂ) (fh ψ f C)) =
      ∑ A, ∑ B, (f A : ℂ) * (f B : ℂ) * G (A - B) := by
  have e : ∀ C : Mt, w C * (fh ψ f C * (starRingEnd ℂ) (fh ψ f C)) =
      ∑ A, ∑ B, (f A : ℂ) * (f B : ℂ) * (w C * chi ψ C (A - B)) := by
    intro C
    unfold fh
    rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← chi_neg, sub_eq_add_neg, chi_add]
    ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← Finset.mul_sum, hG]

lemma parseval (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (f : Mt → ℝ) :
    ∑ C, ‖fh ψ f C‖ ^ 2 = (Fintype.card Mt : ℝ) * ∑ A, f A ^ 2 := by
  have h := quad ψ f (fun _ => 1) (fun D => if D = 0 then (Fintype.card Mt : ℂ) else 0)
    (fun D => by simp only [one_mul]; exact mat_orth ψ hψ D)
  have h2 : ((∑ C, ‖fh ψ f C‖ ^ 2 : ℝ) : ℂ) = (((Fintype.card Mt : ℝ) * ∑ A, f A ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp only [← Complex.mul_conj']
    simp only [one_mul] at h
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_eq_single A]
    · rw [sub_self, if_pos rfl]; ring
    · intro B _ hB
      rw [if_neg (sub_ne_zero.mpr (Ne.symm hB)), mul_zero]
    · simp
  exact_mod_cast h2

lemma walk_form (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (f : Mt → ℝ) :
    ∑ C : Mt, ((Fintype.card F : ℝ) ^ C.rank)⁻¹ * ‖fh ψ f C‖ ^ 2 =
      (Fintype.card Mt : ℝ) * ∑ A, f A * applyK (additiveKernel (F := F) (n := n)) f A := by
  have hG : ∀ D : Mt, ∑ C : Mt, ((Fintype.card F : ℂ) ^ C.rank)⁻¹ * chi ψ C D =
      (Fintype.card Mt : ℂ) * ((additiveKernel D (0 : Mt) : ℝ) : ℂ) := by
    intro D
    have e1 : ∀ C : Mt, ((Fintype.card F : ℂ) ^ C.rank)⁻¹ * chi ψ C D =
        ((Fintype.card F : ℂ) ^ (2 * n))⁻¹ *
          ∑ u : Fin n → F, ∑ v : Fin n → F, chi ψ C (D + vecMulVec u v) := by
      intro C
      rw [← eigen ψ hψ C D, additiveWalk]
    simp only [e1]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [fun u : Fin n → F => Finset.sum_comm (s := (Finset.univ : Finset Mt))
      (t := (Finset.univ : Finset (Fin n → F)))
      (f := fun C v => chi ψ C (D + vecMulVec u v)), mat_orth ψ hψ]
    unfold additiveKernel
    push_cast
    rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul]
    ring
  have h := quad ψ f (fun C => ((Fintype.card F : ℂ) ^ C.rank)⁻¹) _ hG
  have h2 : ((∑ C : Mt, ((Fintype.card F : ℝ) ^ C.rank)⁻¹ * ‖fh ψ f C‖ ^ 2 : ℝ) : ℂ) =
      (((Fintype.card Mt : ℝ) * ∑ A, f A * applyK (additiveKernel (F := F) (n := n)) f A : ℝ) : ℂ) := by
    push_cast
    simp only [← Complex.mul_conj']
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    unfold applyK
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    have e : additiveKernel (A - B) (0 : Mt) = additiveKernel A B := by
      unfold additiveKernel
      congr 3
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hp
        have := congrArg (fun X => X + B) hp
        simp only [zero_add] at this
        rw [← this]; abel
      · intro hp
        rw [← hp]; abel
    rw [e]
    ring
  exact_mod_cast h2

lemma fh_zero (ψ : AddChar F ℂ) (f : Mt → ℝ) : fh ψ f 0 = ∑ A, (f A : ℂ) := by
  simp [fh, chi_zero_left]

lemma exists_psi : ∃ ψ : AddChar F ℂ, ψ ≠ 1 := by
  obtain ⟨ψ, hψ⟩ := (AddChar.exists_apply_ne_zero (α := F) (a := 1)).mpr one_ne_zero
  exact ⟨ψ, AddChar.ne_one_iff.mpr ⟨1, hψ⟩⟩

lemma rank_zero_imp (C : Mt) (h : C.rank = 0) : C = 0 := by
  have h1 : Module.finrank F (LinearMap.range C.mulVecLin) = 0 := h
  have h2 := Submodule.finrank_eq_zero.mp h1
  ext i j
  have h3 : C *ᵥ (Pi.single j 1) ∈ LinearMap.range C.mulVecLin := ⟨_, rfl⟩
  rw [h2, Submodule.mem_bot] at h3
  have h4 := congrFun h3 i
  simpa using h4

lemma card_Mt_pos : (0 : ℝ) < (Fintype.card Mt : ℝ) := by exact_mod_cast Fintype.card_pos

end LS41

open LinSysAmp in
theorem solution {F : Type*} [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    (∀ ψ : AddChar F ℂ, ψ ≠ 1 → ∀ C : Matrix (Fin n) (Fin n) F,
        additiveWalk (chi ψ C) = fun A => ((Fintype.card F : ℂ) ^ C.rank)⁻¹ * chi ψ C A) ∧
      IsPSDUnif (additiveKernel (F := F) (n := n)) ∧
      SecondEigLe (additiveKernel (F := F) (n := n)) (1 / (Fintype.card F : ℝ)) := by
  obtain ⟨ψ, hψ⟩ := LS41.exists_psi (F := F)
  have hq := LS41.card_F_pos (F := F)
  have hN := LS41.card_Mt_pos (F := F) (n := n)
  refine ⟨fun ψ hψ C => funext fun A => LS41.eigen ψ hψ C A, ?_, ?_⟩
  · intro f
    have h := LS41.walk_form ψ hψ f
    have h0 : 0 ≤ ∑ C : Matrix (Fin n) (Fin n) F,
        ((Fintype.card F : ℝ) ^ C.rank)⁻¹ * ‖LS41.fh ψ f C‖ ^ 2 :=
      Finset.sum_nonneg fun C _ => mul_nonneg (inv_nonneg.mpr (pow_pos hq _).le) (sq_nonneg _)
    rw [h] at h0
    exact nonneg_of_mul_nonneg_right h0 hN
  · intro f hf
    have h := LS41.walk_form ψ hψ f
    have hp := LS41.parseval ψ hψ f
    have hle : ∑ C : Matrix (Fin n) (Fin n) F,
        ((Fintype.card F : ℝ) ^ C.rank)⁻¹ * ‖LS41.fh ψ f C‖ ^ 2 ≤
        ∑ C : Matrix (Fin n) (Fin n) F, 1 / (Fintype.card F : ℝ) * ‖LS41.fh ψ f C‖ ^ 2 := by
      refine Finset.sum_le_sum fun C _ => ?_
      by_cases hC : C = 0
      · subst hC
        have : LS41.fh ψ f 0 = 0 := by
          rw [LS41.fh_zero, ← Complex.ofReal_sum, hf, Complex.ofReal_zero]
        rw [this]
        simp
      · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hr : 1 ≤ C.rank := by
          by_contra hcon
          have h0 : C.rank = 0 := by omega
          exact hC (LS41.rank_zero_imp C h0)
        rw [one_div]
        have h1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
        have h2 : (Fintype.card F : ℝ) ^ 1 ≤ (Fintype.card F : ℝ) ^ C.rank :=
          pow_le_pow_right₀ h1 hr
        rw [pow_one] at h2
        exact inv_anti₀ hq h2
    rw [h, ← Finset.mul_sum, hp] at hle
    have : (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) *
        ∑ A, f A * applyK (additiveKernel (F := F) (n := n)) f A ≤
        (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) *
          (1 / (Fintype.card F : ℝ) * ∑ A, f A ^ 2) := by
      rw [mul_left_comm]; exact hle
    exact le_of_mul_le_mul_left this hN
