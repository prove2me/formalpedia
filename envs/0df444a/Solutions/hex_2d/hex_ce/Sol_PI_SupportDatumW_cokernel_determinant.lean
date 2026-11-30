-- Prove2me | solution 1 for PI.SupportDatumW.cokernel_determinant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:43:06.80467+00:00
-- url     : https://prove2.me/submissions/d3c53ac3-f50b-4248-9dd5-7068027c5260

import Mathlib
import Definitions.hex_e7.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_ExistsMulOfRangeLe
import Theorems.hex_6a.hex_54.Thm_PI_SupportDatumW_exists_lift
import Theorems.hex_bc.hex_47.Thm_PI_SupportDatumW_exists_mul_of_range_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.SupportDatumW
open Matrix
namespace PI.SupportDatumW
theorem _root_.solution : CokDet := by
  intro R _ n Z Z' _ hZ' ⟨φ⟩
  classical
  obtain ⟨A, hA⟩ := exists_lift Z Z' φ.toLinearMap
  obtain ⟨A', hA'⟩ := exists_lift Z' Z φ.symm.toLinearMap
  set M1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := fromBlocks 1 0 A Z' with hM1
  set M2 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := fromBlocks Z A' 0 1 with hM2
  have h12 : LinearMap.range M1.mulVecLin ≤ LinearMap.range M2.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    set u := v ∘ Sum.inl with hu
    set w := v ∘ Sum.inr with hw
    set q := A *ᵥ u + Z' *ᵥ w with hq
    have h0 : Submodule.Quotient.mk (p := LinearMap.range Z'.mulVecLin) (Z' *ᵥ w) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨w, rfl⟩
    have hmem : u - A' *ᵥ q ∈ LinearMap.range Z.mulVecLin := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hA', hq,
        Submodule.Quotient.mk_add, h0, add_zero, hA]
      simp
    obtain ⟨p, hp⟩ := hmem
    rw [Matrix.mulVecLin_apply] at hp
    refine ⟨Sum.elim p q, ?_⟩
    have e1 : Z *ᵥ p + A' *ᵥ q = 1 *ᵥ u + 0 *ᵥ w := by rw [hp]; simp
    have e2 : 0 *ᵥ p + 1 *ᵥ q = A *ᵥ u + Z' *ᵥ w := by simp [hq]
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hM1, hM2, fromBlocks_mulVec,
      fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, e1, e2]
  have h21 : LinearMap.range M2.mulVecLin ≤ LinearMap.range M1.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    set p := v ∘ Sum.inl with hp
    set q := v ∘ Sum.inr with hq
    set u := Z *ᵥ p + A' *ᵥ q with hu
    have h0 : Submodule.Quotient.mk (p := LinearMap.range Z.mulVecLin) (Z *ᵥ p) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨p, rfl⟩
    have hmem : q - A *ᵥ u ∈ LinearMap.range Z'.mulVecLin := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hA, hu,
        Submodule.Quotient.mk_add, h0, zero_add, hA']
      simp
    obtain ⟨w, hw⟩ := hmem
    rw [Matrix.mulVecLin_apply] at hw
    refine ⟨Sum.elim u w, ?_⟩
    have e1 : 1 *ᵥ u + 0 *ᵥ w = Z *ᵥ p + A' *ᵥ q := by simp [hu]
    have e2 : A *ᵥ u + Z' *ᵥ w = 0 *ᵥ p + 1 *ᵥ q := by rw [hw]; simp
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hM1, hM2, fromBlocks_mulVec,
      fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, e1, e2]
  obtain ⟨G, hG⟩ := exists_mul_of_range_le M1 M2 h12
  obtain ⟨G', hG'⟩ := exists_mul_of_range_le M2 M1 h21
  have d1 : M1.det = Z'.det := by rw [hM1, det_fromBlocks_zero₁₂]; simp
  have d2 : M2.det = Z.det := by rw [hM2, det_fromBlocks_zero₂₁]; simp
  have e1 : Z'.det = Z.det * G.det := by rw [← d1, ← d2, ← det_mul, ← hG]
  have e2 : Z.det = Z'.det * G'.det := by rw [← d1, ← d2, ← det_mul, ← hG']
  have hzero : (G.det * G'.det - 1) * Z'.det = 0 := by
    calc (G.det * G'.det - 1) * Z'.det = (Z'.det * G'.det) * G.det - Z'.det := by ring
      _ = 0 := by rw [← e2, ← e1, sub_self]
  have hGG : G.det * G'.det = 1 :=
    sub_eq_zero.mp (mem_nonZeroDivisors_iff_right.mp hZ' _ hzero)
  refine ⟨⟨G.det, G'.det, hGG, by rw [mul_comm, hGG]⟩, ?_⟩
  rw [Units.val_mk, e1, mul_comm]
end PI.SupportDatumW
