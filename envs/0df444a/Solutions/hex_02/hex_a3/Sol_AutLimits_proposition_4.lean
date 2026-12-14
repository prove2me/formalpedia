-- Prove2me | solution 1 for AutLimits.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:46:35.688721+00:00
-- url     : https://prove2.me/submissions/563ea68e-6aa9-475a-8b27-7e415582e89b

import Mathlib
import Definitions.hex_28.hex_1b.Def_AutLimits_Constructions

set_option autoImplicit false

open Matrix Pointwise

open AutLimits

namespace P2M_02a3896b

variable {k : ℕ}

lemma blkA_fb (a b c d : Matrix (Fin k) (Fin k) (ZMod 2)) :
    blkA (fromBlocks a c b d) = a := toBlocks_fromBlocks₁₁ _ _ _ _

lemma blkC_fb (a b c d : Matrix (Fin k) (Fin k) (ZMod 2)) :
    blkC (fromBlocks a c b d) = c := toBlocks_fromBlocks₁₂ _ _ _ _

lemma blkB_fb (a b c d : Matrix (Fin k) (Fin k) (ZMod 2)) :
    blkB (fromBlocks a c b d) = b := toBlocks_fromBlocks₂₁ _ _ _ _

lemma blkD_fb (a b c d : Matrix (Fin k) (Fin k) (ZMod 2)) :
    blkD (fromBlocks a c b d) = d := toBlocks_fromBlocks₂₂ _ _ _ _

lemma omega_mul (a b c d : Matrix (Fin k) (Fin k) (ZMod 2)) :
    omegaMat (Fin k) * fromBlocks a c b d = fromBlocks b d a c := by
  simp [omegaMat, fromBlocks_multiply]

lemma mul_omega (a b c d : Matrix (Fin k) (Fin k) (ZMod 2)) :
    fromBlocks a c b d * omegaMat (Fin k) = fromBlocks c a d b := by
  simp [omegaMat, fromBlocks_multiply]

lemma omega_mul_omega : omegaMat (Fin k) * omegaMat (Fin k) = 1 := by
  simp [omegaMat, fromBlocks_multiply, fromBlocks_one]

lemma neg_eq_self_mat (X : Matrix (Fin k) (Fin k) (ZMod 2)) : -X = X := by
  ext i j
  simp only [Matrix.neg_apply]
  exact ZMod.neg_eq_self_mod_two _

lemma factor (a b c d : Matrix (Fin k) (Fin k) (ZMod 2)) (G : GLk k)
    (hG : (G : Matrix (Fin k) (Fin k) (ZMod 2)) = a)
    (h1 : aᵀ * b = bᵀ * a) (h2 : a * cᵀ = c * aᵀ) (h3 : aᵀ * d + bᵀ * c = 1) :
    (b * ((G⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)))ᵀ =
        b * ((G⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) ∧
    (((G⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) * c)ᵀ =
        ((G⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) * c ∧
    Matrix.fromBlocks a c b d =
      Matrix.fromBlocks 1 0 (b * ((G⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2))) 1 *
        diagGL G *
        Matrix.fromBlocks 1 (((G⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) * c) 0 1 := by
  have hAAi : a * ((G⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) = 1 := by
    rw [← hG]; exact G.mul_inv
  have hAiA : ((G⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) * a = 1 := by
    rw [← hG]; exact G.inv_mul
  unfold diagGL
  rw [hG]
  generalize ((G⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) = ai at hAAi hAiA ⊢
  have hAtAit : aᵀ * aiᵀ = 1 := by rw [← transpose_mul, hAiA, transpose_one]
  have hAitAt : aiᵀ * aᵀ = 1 := by rw [← transpose_mul, hAAi, transpose_one]
  have hQ : (b * ai)ᵀ = b * ai := by
    rw [transpose_mul]
    calc aiᵀ * bᵀ = aiᵀ * bᵀ * (a * ai) := by rw [hAAi, Matrix.mul_one]
      _ = aiᵀ * (bᵀ * a) * ai := by simp only [Matrix.mul_assoc]
      _ = aiᵀ * (aᵀ * b) * ai := by rw [h1]
      _ = (aiᵀ * aᵀ) * b * ai := by simp only [Matrix.mul_assoc]
      _ = b * ai := by rw [hAitAt, Matrix.one_mul]
  have hR : (ai * c)ᵀ = ai * c := by
    rw [transpose_mul]
    calc cᵀ * aiᵀ = (ai * a) * cᵀ * aiᵀ := by rw [hAiA, Matrix.one_mul]
      _ = ai * (a * cᵀ) * aiᵀ := by simp only [Matrix.mul_assoc]
      _ = ai * (c * aᵀ) * aiᵀ := by rw [h2]
      _ = ai * c * (aᵀ * aiᵀ) := by simp only [Matrix.mul_assoc]
      _ = ai * c := by rw [hAtAit, Matrix.mul_one]
  have h3' : aᵀ * d = 1 + bᵀ * c := by
    rw [eq_sub_of_add_eq h3, sub_eq_add_neg, neg_eq_self_mat]
  have hD : d = b * ai * c + aiᵀ := by
    calc d = (aiᵀ * aᵀ) * d := by rw [hAitAt, Matrix.one_mul]
      _ = aiᵀ * (aᵀ * d) := by rw [Matrix.mul_assoc]
      _ = aiᵀ * (1 + bᵀ * c) := by rw [h3']
      _ = (b * ai)ᵀ * c + aiᵀ := by
        rw [Matrix.mul_add, Matrix.mul_one, transpose_mul, Matrix.mul_assoc, add_comm]
      _ = b * ai * c + aiᵀ := by rw [hQ]
  refine ⟨hQ, hR, ?_⟩
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [fromBlocks_inj]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hAAi, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hAiA, Matrix.mul_one]
  · rw [Matrix.mul_assoc b ai a, hAiA, Matrix.mul_one, ← Matrix.mul_assoc, hD]

end P2M_02a3896b

open P2M_02a3896b in
theorem solution {k : ℕ} (M : Sp (Fin k)) :
    (IsPreservingType (toBMat M) → ∃ A : GLk k,
      (A : Matrix (Fin k) (Fin k) (ZMod 2)) = blkA (toBMat M) ∧
      (blkB (toBMat M) * ((A⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)))ᵀ =
        blkB (toBMat M) * ((A⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) ∧
      (((A⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) * blkC (toBMat M))ᵀ =
        ((A⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) * blkC (toBMat M) ∧
      toBMat M =
        Matrix.fromBlocks 1 0 (blkB (toBMat M) * ((A⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2))) 1 *
          diagGL A *
          Matrix.fromBlocks 1 (((A⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) * blkC (toBMat M)) 0 1) ∧
    (IsPurePreservingType (toBMat M) → ∃ A : GLk k, toBMat M = diagGL A) ∧
    (omegaMat (Fin k) * toBMat M =
        Matrix.fromBlocks (blkB (toBMat M)) (blkD (toBMat M)) (blkA (toBMat M)) (blkC (toBMat M)) ∧
      toBMat M * omegaMat (Fin k) =
        Matrix.fromBlocks (blkC (toBMat M)) (blkA (toBMat M)) (blkD (toBMat M)) (blkB (toBMat M)) ∧
      (IsExchangeType (omegaMat (Fin k) * toBMat M) ↔ IsPreservingType (toBMat M)) ∧
      (IsExchangeType (toBMat M * omegaMat (Fin k)) ↔ IsPreservingType (toBMat M)) ∧
      (IsPreservingType (omegaMat (Fin k) * toBMat M) ↔ IsExchangeType (toBMat M)) ∧
      (IsPreservingType (toBMat M * omegaMat (Fin k)) ↔ IsExchangeType (toBMat M)) ∧
      (IsPureExchangeType (omegaMat (Fin k) * toBMat M) ↔ IsPurePreservingType (toBMat M)) ∧
      (IsPureExchangeType (toBMat M * omegaMat (Fin k)) ↔ IsPurePreservingType (toBMat M)) ∧
      (IsPurePreservingType (omegaMat (Fin k) * toBMat M) ↔ IsPureExchangeType (toBMat M)) ∧
      (IsPurePreservingType (toBMat M * omegaMat (Fin k)) ↔ IsPureExchangeType (toBMat M))) ∧
    (IsExchangeType (toBMat M) → ∃ B : GLk k,
      (B : Matrix (Fin k) (Fin k) (ZMod 2)) = blkB (toBMat M) ∧
      (blkA (toBMat M) * ((B⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)))ᵀ =
        blkA (toBMat M) * ((B⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) ∧
      (((B⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) * blkD (toBMat M))ᵀ =
        ((B⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) * blkD (toBMat M) ∧
      toBMat M = omegaMat (Fin k) *
        Matrix.fromBlocks 1 0 (blkA (toBMat M) * ((B⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2))) 1 *
          diagGL B *
          Matrix.fromBlocks 1 (((B⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) * blkD (toBMat M)) 0 1) ∧
    (IsPureExchangeType (toBMat M) → ∃ B : GLk k,
      toBMat M = omegaMat (Fin k) * diagGL B ∧
      toBMat M = Matrix.fromBlocks 0 ((B⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2))ᵀ
        (B : Matrix (Fin k) (Fin k) (ZMod 2)) 0) := by
  obtain ⟨a, b, c, d, hM⟩ : ∃ a b c d : Matrix (Fin k) (Fin k) (ZMod 2),
      toBMat M = fromBlocks a c b d := ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  have hX : fromBlocks a c b d ∈ Matrix.symplecticGroup (Fin k) (ZMod 2) := hM ▸ M.2
  rw [hM]
  simp only [blkA_fb, blkB_fb, blkC_fb, blkD_fb]
  obtain ⟨h1, h2, h3⟩ := SymplecticGroup.fromBlocks_mem_iff.mp hX
  have hXT : fromBlocks aᵀ bᵀ cᵀ dᵀ ∈ Matrix.symplecticGroup (Fin k) (ZMod 2) := by
    rw [← fromBlocks_transpose]; exact SymplecticGroup.transpose_mem hX
  obtain ⟨h4, h5, h6⟩ := SymplecticGroup.fromBlocks_mem_iff.mp hXT
  simp only [transpose_transpose] at h4 h5 h6
  -- h1 : aᵀ * b = bᵀ * a ; h3 : aᵀ * d - bᵀ * c = 1
  -- h4 : a * cᵀ = c * aᵀ ; h5 : b * dᵀ = d * bᵀ
  have h3a : aᵀ * d + bᵀ * c = 1 := by rw [← h3, sub_eq_add_neg, neg_eq_self_mat]
  have h3b : bᵀ * c + aᵀ * d = 1 := by rw [add_comm]; exact h3a
  refine ⟨fun hP => ?_, fun hPP => ?_, ?_, fun hE => ?_, fun hPE => ?_⟩
  · -- part 1
    have ha : IsUnit a := (Matrix.isUnit_iff_isUnit_det a).mpr (by
      simpa [IsPreservingType, blkA_fb] using hP.1)
    exact ⟨ha.unit, ha.unit_spec, factor a b c d ha.unit ha.unit_spec h1 h4 h3a⟩
  · -- part 2
    obtain ⟨hP, hb, hc⟩ := hPP
    simp only [blkB_fb, blkC_fb] at hb hc
    have ha : IsUnit a := (Matrix.isUnit_iff_isUnit_det a).mpr (by
      simpa [IsPreservingType, blkA_fb] using hP.1)
    refine ⟨ha.unit, ?_⟩
    have := (factor a b c d ha.unit ha.unit_spec h1 h4 h3a).2.2
    rw [this, hb, hc]
    simp [fromBlocks_one]
  · -- part 3
    simp only [omega_mul, mul_omega, IsExchangeType, IsPreservingType, IsPureExchangeType,
      IsPurePreservingType, blkA_fb, blkB_fb, blkC_fb, blkD_fb]
    tauto
  · -- part 4
    have hb : IsUnit b := (Matrix.isUnit_iff_isUnit_det b).mpr (by
      simpa [IsExchangeType, blkB_fb] using hE.1)
    refine ⟨hb.unit, hb.unit_spec, ?_⟩
    obtain ⟨hQ, hR, hF⟩ := factor b a d c hb.unit hb.unit_spec h1.symm h5 h3b
    refine ⟨hQ, hR, ?_⟩
    calc fromBlocks a c b d = omegaMat (Fin k) * (omegaMat (Fin k) * fromBlocks a c b d) := by
          rw [← Matrix.mul_assoc, omega_mul_omega, Matrix.one_mul]
      _ = omegaMat (Fin k) * fromBlocks b d a c := by rw [omega_mul]
      _ = _ := by rw [hF]; simp only [Matrix.mul_assoc]
  · -- part 5
    obtain ⟨hE, ha, hd⟩ := hPE
    simp only [blkA_fb, blkD_fb] at ha hd
    have hb : IsUnit b := (Matrix.isUnit_iff_isUnit_det b).mpr (by
      simpa [IsExchangeType, blkB_fb] using hE.1)
    refine ⟨hb.unit, ?_, ?_⟩
    · have hF := (factor b a d c hb.unit hb.unit_spec h1.symm h5 h3b).2.2
      calc fromBlocks a c b d = omegaMat (Fin k) * (omegaMat (Fin k) * fromBlocks a c b d) := by
            rw [← Matrix.mul_assoc, omega_mul_omega, Matrix.one_mul]
        _ = omegaMat (Fin k) * fromBlocks b d a c := by rw [omega_mul]
        _ = _ := by rw [hF, ha, hd]; simp [fromBlocks_one]
    · have hF := (factor b a d c hb.unit hb.unit_spec h1.symm h5 h3b).2.2
      calc fromBlocks a c b d = omegaMat (Fin k) * (omegaMat (Fin k) * fromBlocks a c b d) := by
            rw [← Matrix.mul_assoc, omega_mul_omega, Matrix.one_mul]
        _ = omegaMat (Fin k) * fromBlocks b d a c := by rw [omega_mul]
        _ = _ := by
          rw [hF, ha, hd]
          simp only [Matrix.zero_mul, Matrix.mul_zero, fromBlocks_one, Matrix.one_mul,
            Matrix.mul_one, diagGL, hb.unit_spec, omega_mul]
