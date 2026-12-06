-- Prove2me | solution 2 for GlobalTheory.PtEx.exists_liesAt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:02:43.087551+00:00
-- url     : https://prove2.me/submissions/0197fa23-b56c-4326-ad23-35a5a703da02

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
import Theorems.hex_ce.hex_be.Thm_GlobalTheory_IntTerm_Gq_mul
import Theorems.hex_ad.hex_64.Thm_GlobalTheory_IntTerm_LieN_of_mul
import Theorems.hex_b3.hex_d7.Thm_GlobalTheory_IntTerm_LiesAt_mul
import Theorems.hex_4f.hex_f1.Thm_GlobalTheory_IntTerm_cT_mul
import Theorems.hex_ae.hex_04.Thm_GlobalTheory_IntTerm_isFrame_mul
import Theorems.hex_eb.hex_8d.Thm_GlobalTheory_IntTerm_pairM_mul
import Theorems.hex_38.hex_d0.Thm_GlobalTheory_IntTerm_strict_conj
import Theorems.hex_ff.hex_7d.Thm_GlobalTheory_IntTerm_up_inv
import Theorems.hex_1f.hex_fb.Thm_GlobalTheory_IntTerm_up_mul_inv
import Theorems.hex_c1.hex_5e.Thm_GlobalTheory_IntTerm_up_one
import Theorems.hex_94.hex_12.Thm_GlobalTheory_PtEx_cT_cT
import Theorems.hex_2a.hex_cb.Thm_GlobalTheory_PtEx_exists_lieN
import Theorems.hex_20.hex_c6.Thm_GlobalTheory_PtEx_exists_lo_mono_up
import Theorems.hex_86.hex_23.Thm_GlobalTheory_PtEx_exists_point
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_PtEx_isStrict_single
import Theorems.hex_72.hex_de.Thm_GlobalTheory_PtEx_simpleSum_single
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
namespace GlobalTheory.IntTerm
variable {E : Type} [Field E]
section Field
variable {σ : E →+* E} {n r : ℕ} {J s Y : Matrix (Fin n) (Fin n) E} {P P' : Matrix (Fin n) (Fin (r + 1)) E}
  {u v A Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
theorem Relevant.mul (h : Relevant σ J P P') (hu : IsUp u) (hv : IsUp v) : Relevant σ J (P * u) (P' * v) := by
  intro Y A A' h1 h2
  have := h _ _ _ (h1.of_mul hu) (h2.of_mul hv)
  rwa [(strict_conj (up_inv hu) hu h1.2.1).2, (strict_conj (up_inv hv) hv h2.2.1).2] at this
end Field
end GlobalTheory.IntTerm
end
end
section
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntTerm
namespace GlobalTheory.PtEx
variable {E : Type} [Field E]
section Generic
variable {σ : E →+* E} {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {T T' : E}
  {P P' : Matrix (Fin n) (Fin (r + 1)) E} {Z A A' : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
variable [CharZero E]
theorem inversion_of_relevant (hσ : ∀ x, σ (σ x) = x) (hJ : cT σ J = J) (hP : IsFrame σ J T P)
    (hP' : IsFrame σ J T' P') {w : Equiv.Perm (Fin (r + 1))} {d : Fin (r + 1) → E} (hd : ∀ a, d a ≠ 0)
    (eZ : Z = pairM σ J P' P) (hM : Z = Matrix.of fun a b => if a = w b then d b else 0) (hZ : Z.det ≠ 0)
    (hG : Gq σ T T' Z ≠ 0) (hR : Relevant σ J P P') {a b : Fin (r + 1)} (hab : a < b)
    (hw : (w a : ℕ) = w b + 1) : (b : ℕ) = a + 1 ∧ d a = -d b := by
  have key (c : E) : c * (d a + if (b : ℕ) = a + 1 then d b else 0) +
      σ (c * (d a + if (b : ℕ) = a + 1 then d b else 0)) = 0 := by
    obtain ⟨Y, h1, h2⟩ := exists_lieN hσ hJ hP hP' eZ hZ hG
      (isStrict_single (a := w b) (b := w a) (by rw [Fin.lt_def]; omega) (σ (-(c * d a))))
      (isStrict_single hab (c * d b)) (by
        have e : cT σ (Matrix.single (w b) (w a) (σ (-(c * d a)))) = Matrix.single (w a) (w b) (-(c * d a)) := by
          ext i j
          simp only [cT, Matrix.transpose_apply, Matrix.map_apply, Matrix.single_apply, apply_ite σ, hσ, map_zero,
            and_comm]
        rw [e, hM]
        ext i j
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.single_apply, Matrix.of_apply, Matrix.zero_apply]
        rw [Finset.sum_eq_single (w b) (fun k _ hk => by simp [hk.symm]) (by simp),
          Finset.sum_eq_single a (fun k _ hk => by simp [hk.symm]) (by simp)]
        by_cases h1 : w a = i <;> by_cases h2 : b = j
        · subst h1 h2; simp; ring
        · simp [h2]
        · simp [h1, Ne.symm h1]
        · simp [h2])
    have := hR _ _ _ h1 h2
    rw [simpleSum_single, simpleSum_single, if_pos hw] at this
    split_ifs at this ⊢ <;> simp only [map_sub, map_neg, map_mul, map_add, map_zero, hσ] at this ⊢ <;>
      linear_combination -this
  have h0 : (d a + if (b : ℕ) = a + 1 then d b else 0) = 0 := by
    by_contra h
    have := key (d a + if (b : ℕ) = a + 1 then d b else 0)⁻¹
    rw [inv_mul_cancel₀ h, map_one] at this
    norm_num at this
  by_cases h : (b : ℕ) = a + 1
  · rw [if_pos h] at h0
    exact ⟨h, eq_neg_of_add_eq_zero_left h0⟩
  · rw [if_neg h, add_zero] at h0
    exact absurd h0 (hd a)
end Generic
end GlobalTheory.PtEx
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntTerm
open GlobalTheory GlobalTheory.PtEx
variable {E : Type} [Field E]
variable {σ : E →+* E} {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {T T' : E}
  {P P' : Matrix (Fin n) (Fin (r + 1)) E} {Z A A' : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
variable [CharZero E]
theorem solution (hσ : ∀ x, σ (σ x) = x) (hJ : IsHermU σ J) (hP : IsFrame σ J T P)
    (hP' : IsFrame σ J T' P') (eZ : Z = pairM σ J P' P) (hZ : Z.det ≠ 0) (hG : Gq σ T T' Z ≠ 0)
    (hR : Relevant σ J P P') : ∃ w, LiesAt w Z := by
  obtain ⟨l, u, w, d, hl, hu, hd, e⟩ := exists_lo_mono_up hZ
  set M : Matrix (Fin (r + 1)) (Fin (r + 1)) E := Matrix.of fun a b => if a = w b then d b else 0 with hM
  have hv : IsUp (cT σ l) := fun i j =>
    ⟨fun h => by simp [cT, (hl j i).1 h], fun h => by simp [cT, (hl j i).2 h.symm]⟩
  have e1 : cT σ (cT σ l)⁻¹ * l = 1 := by
    conv_lhs => enter [2]; rw [← cT_cT hσ l]
    rw [← _root_.GlobalTheory.IntTerm.cT_mul, up_mul_inv hv]
    ext i j
    simp [cT, Matrix.one_apply, eq_comm]
  have e2 : M = pairM σ J (P' * u⁻¹) (P * (cT σ l)⁻¹) := by
    rw [pairM_mul, ← eZ, e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, Matrix.one_mul, Matrix.mul_assoc,
      up_mul_inv hu, Matrix.mul_one]
  have h1 : M.det ≠ 0 := fun h => hZ (by rw [e, Matrix.det_mul, Matrix.det_mul, h, mul_zero, zero_mul])
  have h2 : Gq σ T T' M ≠ 0 := by rwa [e, Gq_mul T T' hl hu] at hG
  obtain ⟨p, hp⟩ := exists_point w (fun b => d b * (-1) ^ (r - (b : ℕ)))
    (fun a => mul_ne_zero (hd a) (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))) fun a b hab hw => by
      obtain ⟨k1, k2⟩ := inversion_of_relevant hσ hJ.1 (isFrame_mul hP (up_inv hv)) (isFrame_mul hP' (up_inv hu))
        hd e2 hM h1 h2 (hR.mul (up_inv hv) (up_inv hu)) hab hw
      refine ⟨k1, ?_⟩
      rw [k2, show r - (a : ℕ) = r - (b : ℕ) + 1 by have := b.2; omega, pow_succ]
      ring
  refine ⟨p, e ▸ LiesAt.mul ⟨1, 1, fun _ _ => ⟨fun h => Matrix.one_apply_ne h.ne,
    fun h => h ▸ Matrix.one_apply_eq _⟩, up_one, ?_⟩ hl hu⟩
  rw [hp, Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp [eps, hM]
