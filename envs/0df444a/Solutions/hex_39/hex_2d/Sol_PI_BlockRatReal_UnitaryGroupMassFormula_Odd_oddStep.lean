-- Prove2me | solution 1 for PI.BlockRatReal.UnitaryGroupMassFormula.Odd.oddStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:38:55.234945+00:00
-- url     : https://prove2.me/submissions/0212ffad-5fa0-496d-8e7a-08f5f8dd5f41

import Mathlib
import Definitions.hex_26.hex_71.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RationalRealBlocks_EvenStep
import Definitions.hex_4c.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RationalRealBlocks_Bridge
import Definitions.hex_e1.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OddDualWeylJacobian_OddDualWeylFactorization
import Definitions.hex_0b.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RationalRealBlocks_MapDetGenM
import Theorems.hex_28.hex_99.Thm_PI_BlockRatReal_UnitaryGroupMassFormula_Odd_rel_map
import Theorems.hex_c8.hex_a3.Thm_PI_BlockRatReal_UnitaryGroupMassFormula_Odd_sgnK_map
import Theorems.hex_ca.hex_92.Thm_Formalism_GradedWeylDivisibility_applyWord_cons
import Theorems.hex_67.hex_e4.Thm_Formalism_GradedWeylDivisibility_applyWord_nil
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_1d.hex_b4.Thm_PI_BlockRatReal_UnitaryGroupMassFormula_eval_map_rowAct
import Theorems.hex_94.hex_71.Thm_PI_BlockRatReal_UnitaryGroupMassFormula_map_map_int
import Theorems.hex_69.hex_ca.Thm_PI_BlockRatReal_UnitaryGroupMassFormula_s1
import Theorems.hex_59.hex_bd.Thm_PI_BlockRatReal_UnitaryGroupMassFormula_s2
import Theorems.hex_b6.hex_df.Thm_PI_OddDualWeyl_EvA_revCol_eq
import Theorems.hex_af.hex_b7.Thm_PI_OddDualWeyl_antitone_lamStar
import Theorems.hex_43.hex_6d.Thm_PI_OddDualWeyl_applyWord_cons
import Theorems.hex_f7.hex_66.Thm_PI_OddDualWeyl_applyWord_nil
import Theorems.hex_eb.hex_8e.Thm_PI_OddDualWeyl_degreeBalance
import Theorems.hex_38.hex_51.Thm_PI_OddDualWeyl_evalDuality
import Theorems.hex_86.hex_3b.Thm_PI_OddDualWeyl_hermitianDiagonalization
import Theorems.hex_42.hex_9f.Thm_PI_OddDualWeyl_highestWeightDual_of
import Theorems.hex_5c.hex_86.Thm_PI_OddDualWeyl_highest_weight_divisibility
import Theorems.hex_76.hex_34.Thm_PI_OddDualWeyl_highest_weight_multiplicity
import Theorems.hex_62.hex_e0.Thm_PI_OddDualWeyl_jacobiMinorReverse
import Theorems.hex_8c.hex_35.Thm_PI_OddDualWeyl_lowestWeightMem
import Theorems.hex_41.hex_30.Thm_PI_OddDualWeyl_rel_add
import Theorems.hex_fd.hex_fe.Thm_PI_OddDualWeyl_rel_natMul
import Theorems.hex_7c.hex_43.Thm_PI_OddDualWeyl_rel_smul
import Theorems.hex_0e.hex_01.Thm_PI_OddDualWeyl_rel_zero
import Theorems.hex_4f.hex_89.Thm_PI_OddDualWeyl_revCol_eq
import Theorems.hex_f3.hex_b4.Thm_PI_OddDualWeyl_rowOpIntertwining
import Theorems.hex_ff.hex_2e.Thm_PI_OddDualWeyl_weight_homomorphism
import Theorems.hex_5a.hex_0f.Thm_PI_OddDualWeyl_weyl_rowDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply


section
open MvPolynomial Matrix
noncomputable section
namespace PI.BlockRatReal.UnitaryGroupMassFormula.Odd
open PI.OddDualWeyl
private theorem exists_weyl_lamStar_rel_of_mem_weyl (R : Type) [CommRing R] (m : ℕ) (lam : Fin (m + 1) → ℤ)
    (hlam : Antitone lam) (f : MvPolynomial (Fin (m + 1) × Fin (m + 1)) R)
    (hf : f ∈ PI.OddDualWeyl.weyl R (m + 1) (m + 1) le_rfl (PI.OddDualWeyl.nuOf lam)) :
    ∃ f' ∈ PI.OddDualWeyl.weyl R (m + 1) (m + 1) le_rfl (PI.OddDualWeyl.nuOf (lamStar lam)),
      PI.OddDualWeyl.Rel R (m + 1) (expM lam) f f' := by
  have hgen : ∀ w : List (Fin (m + 1) × Fin (m + 1) × ℕ),
      PI.OddDualWeyl.MH R (PI.OddDualWeyl.applyWord R w
        (PI.OddDualWeyl.hw R le_rfl (PI.OddDualWeyl.nuOf lam))) ∧
      ∃ f' ∈ PI.OddDualWeyl.weyl R (m + 1) (m + 1) le_rfl (PI.OddDualWeyl.nuOf (lamStar lam)),
        PI.OddDualWeyl.Rel R (m + 1) (expM lam)
          (PI.OddDualWeyl.applyWord R w (PI.OddDualWeyl.hw R le_rfl (PI.OddDualWeyl.nuOf lam))) f' := by
    intro w
    induction w with
    | nil =>
      rw [PI.OddDualWeyl.applyWord_nil]
      refine ⟨PI.OddDualWeyl.highest_weight_multiplicity R (m + 1) _, ?_⟩
      obtain ⟨u, -, hu⟩ := PI.OddDualWeyl.highestWeightDual_of PI.OddDualWeyl.jacobiMinorReverse R m lam hlam
      refine ⟨C u * PI.OddDualWeyl.low R (PI.OddDualWeyl.nuOf (lamStar lam)), ?_, hu⟩
      rw [MvPolynomial.C_mul']
      exact Submodule.smul_mem _ u (PI.OddDualWeyl.lowestWeightMem R (m + 1) _)
    | cons x w ih =>
      obtain ⟨hMH, f', hf', hrel⟩ := ih
      rw [PI.OddDualWeyl.applyWord_cons]
      refine ⟨PI.OddDualWeyl.highest_weight_divisibility R (m + 1) _ _ _ _ hMH, ?_⟩
      by_cases hab : x.1 = x.2.1
      · obtain ⟨d, hd⟩ := hMH x.1
        have hdiag := PI.OddDualWeyl.hermitianDiagonalization R (m + 1) x.1 x.2.2 d _ hd
        rw [← hab, hdiag]
        refine ⟨(d.choose x.2.2 : MvPolynomial _ R) * f', ?_, PI.OddDualWeyl.rel_natMul _ hrel⟩
        rw [← nsmul_eq_mul]
        exact Submodule.smul_of_tower_mem _ _ hf'
      · refine ⟨(-1) ^ x.2.2 * PI.OddDualWeyl.rowDiv R x.2.1 x.1 x.2.2 f', ?_,
          PI.OddDualWeyl.rowOpIntertwining R (m + 1) _ x.1 x.2.1 x.2.2 _ _ hab hrel⟩
        have hm := PI.OddDualWeyl.weyl_rowDiv x.2.1 x.1 x.2.2 hf'
        rcases neg_one_pow_eq_or (MvPolynomial (Fin (m + 1) × Fin (m + 1)) R) x.2.2 with h | h
        · rw [h, one_mul]
          exact hm
        · rw [h, neg_one_mul]
          exact Submodule.neg_mem _ hm
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w, rfl⟩ := hg
    exact (hgen w).2
  | zero => exact ⟨0, Submodule.zero_mem _, PI.OddDualWeyl.rel_zero⟩
  | add g h _ _ hg hh =>
    obtain ⟨g', hg', hrg⟩ := hg
    obtain ⟨h', hh', hrh⟩ := hh
    exact ⟨g' + h', Submodule.add_mem _ hg' hh', PI.OddDualWeyl.rel_add hrg hrh⟩
  | smul c g _ hg =>
    obtain ⟨g', hg', hrg⟩ := hg
    exact ⟨c • g', Submodule.smul_mem _ c hg', PI.OddDualWeyl.rel_smul c hrg⟩
end PI.BlockRatReal.UnitaryGroupMassFormula.Odd
end
end

set_option autoImplicit false
open MvPolynomial Matrix
noncomputable section
open PI PI.BlockRatReal PI.BlockRatReal.UnitaryGroupMassFormula PI.BlockRatReal.UnitaryGroupMassFormula.Odd
open PI.OddDualWeyl
namespace PI.BlockRatReal.UnitaryGroupMassFormula.Odd
theorem _root_.solution : PI.BlockRatReal.OddStep := by
  intro m LL _ embLL lam hlam M0 f hf
  have hf0 : f ∈ PI.OddDualWeyl.weyl ℤ (m + 1) (m + 1) le_rfl (PI.OddDualWeyl.nuOf lam) := hf
  obtain ⟨f', hf', hrel⟩ := exists_weyl_lamStar_rel_of_mem_weyl ℤ m lam hlam f hf0
  have hstar : Antitone (lamStar lam) := PI.OddDualWeyl.antitone_lamStar hlam
  have hν : Antitone (PI.BlockRatReal.nuOf (fun i : Fin (m + 1) => -lam i.rev)) := by
    intro i j hij
    exact Int.toNat_le_toNat (sub_le_sub_right (hstar hij) _)
  set e' : ℤ := -lam (Fin.last m).rev with he'
  set c : LL := (M0 : Matrix (Fin (m + 1)) (Fin (m + 1)) LL).det ^ e' * sgnK LL m ^ e' with hc
  refine ⟨C c * Formalism.GradedWeylDivisibility.rowAct LL (M0 : Matrix (Fin (m + 1)) (Fin (m + 1)) LL)ᵀ
    (MvPolynomial.map (Int.castRingHom LL) f'), ?_, ?_⟩
  · rw [MvPolynomial.C_mul']
    refine Submodule.smul_mem _ c ?_
    exact PI.BlockRatReal.UnitaryGroupMassFormula.s2 _ _ _ _
      (PI.BlockRatReal.UnitaryGroupMassFormula.s1 (Int.castRingHom LL) (m + 1) _ hν f' hf')
  · intro y hy
    have hdet0 : IsUnit (M0 : Matrix (Fin (m + 1)) (Fin (m + 1)) LL).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp M0.isUnit
    set Mc := (M0 : Matrix (Fin (m + 1)) (Fin (m + 1)) LL).map embLL with hMc
    have hdetMc : Mc.det = embLL (M0 : Matrix (Fin (m + 1)) (Fin (m + 1)) LL).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
    have ha : embLL (M0 : Matrix (Fin (m + 1)) (Fin (m + 1)) LL).det ≠ 0 :=
      (map_ne_zero embLL).mpr hdet0.ne_zero
    have hU : IsUnit Mc.det := by
      rw [hdetMc]
      exact isUnit_iff_ne_zero.mpr ha
    have hz : revCol ((Mc * y)⁻¹ᵀ) = Mc⁻¹ᵀ * revCol y⁻¹ᵀ := by
      rw [Matrix.mul_inv_rev, Matrix.transpose_mul, revCol_eq (Mc⁻¹ᵀ * y⁻¹ᵀ), revCol_eq y⁻¹ᵀ,
        Matrix.mul_assoc]
    have hz' : ((Mc * y)⁻¹ᵀ).submatrix id Fin.rev = Mc⁻¹ᵀ * revCol y⁻¹ᵀ := hz
    have hg : ((M0 : Matrix (Fin (m + 1)) (Fin (m + 1)) LL)ᵀ).map embLL * Mc⁻¹ᵀ = 1 := by
      rw [Matrix.transpose_map, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hU,
        Matrix.transpose_one]
    have hev := PI.OddDualWeyl.evalDuality ℂ m (lam (Fin.last m)) e'
      (PI.OddDualWeyl.degW (PI.OddDualWeyl.nuOf (lamStar lam))) (expM lam)
      (MvPolynomial.map (Int.castRingHom ℂ) f) (MvPolynomial.map (Int.castRingHom ℂ) f')
      (PI.OddDualWeyl.degreeBalance m lam hlam)
      (rel_map (Int.castRingHom ℂ) (m + 1) _ f f' hrel)
      ((PI.OddDualWeyl.weight_homomorphism ℤ (m + 1) _ f' hf').map (Int.castRingHom ℂ)) y hy
    rw [hev]
    rw [map_mul, map_C, map_mul, eval_C, PI.BlockRatReal.UnitaryGroupMassFormula.eval_map_rowAct, hz',
      ← Matrix.mul_assoc, hg, Matrix.one_mul, PI.BlockRatReal.UnitaryGroupMassFormula.map_map_int]
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv, hdetMc, Ring.inverse_eq_inv']
    rw [hc]
    simp only [map_mul, eval_C, map_zpow₀, sgnK_map]
    rw [mul_zpow, _root_.inv_zpow]
    have hA : embLL (M0 : Matrix (Fin (m + 1)) (Fin (m + 1)) LL).det ^ e' ≠ 0 := zpow_ne_zero _ ha
    calc _ = ((embLL (M0 : Matrix (Fin (m + 1)) (Fin (m + 1)) LL).det ^ e')⁻¹ *
          embLL (M0 : Matrix (Fin (m + 1)) (Fin (m + 1)) LL).det ^ e') *
          ((revCol y⁻¹ᵀ).det ^ e' * (sgnK ℂ m ^ e' *
            (eval fun x => revCol y⁻¹ᵀ x.1 x.2) ((MvPolynomial.map (Int.castRingHom ℂ)) f'))) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hA, one_mul]
end PI.BlockRatReal.UnitaryGroupMassFormula.Odd
