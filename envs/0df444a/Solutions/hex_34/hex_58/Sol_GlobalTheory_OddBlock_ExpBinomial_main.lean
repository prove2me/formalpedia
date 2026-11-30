-- Prove2me | solution 1 for GlobalTheory.OddBlock.ExpBinomial.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:42:25.520914+00:00
-- url     : https://prove2.me/submissions/b50569c1-818a-40b5-9593-43995478c22b

import Mathlib
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_04.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuation
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_7d.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LegendreBoundsFactorialMultiIndexCapelliStatement
import Definitions.hex_86.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DetFrobeniusSubPowSupportStatement
import Definitions.hex_2b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_WeightNonnegExpOfWeightGeInvPrimeSubOneStatement
import Definitions.hex_60.hex_24.Def_Formalism_LocalToGlobal_CharacterGerms_BiadditiveInSingleVariables
import Definitions.hex_ba.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FactorialWeightedPairingDetPowProportionalStatement
import Definitions.hex_a7.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DeterminantPairingQuotientValuationLowerBoundStatement
import Definitions.hex_f5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ProdIccMulFactorial
import Definitions.hex_0d.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LegendreAndCapelli
import Definitions.hex_42.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_RadiiValuationDifferences
import Definitions.hex_ce.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NewtonBoundPosAndNewtonStep
import Definitions.hex_78.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BlockValueOnRowsEqStatement
import Definitions.hex_d5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_SumEqOfIsHomogeneous
import Theorems.hex_ec.hex_1c.Thm_GlobalTheory_OddBlock_expShift
import Theorems.hex_de.hex_72.Thm_GlobalTheory_OddBlock_ExpBinomial_act_monomial
import Theorems.hex_bc.hex_56.Thm_GlobalTheory_OddBlock_ExpBinomial_act_eq
import Theorems.hex_27.hex_3a.Thm_GlobalTheory_OddBlock_ExpBinomial_act_mul
import Theorems.hex_68.hex_8d.Thm_GlobalTheory_OddBlock_ExpBinomial_pair_apply
import Theorems.hex_41.hex_67.Thm_GlobalTheory_OddBlock_ExpBinomial_coeff_homPart
import Theorems.hex_46.hex_4e.Thm_GlobalTheory_OddBlock_ExpBinomial_homPart_isHomogeneous
import Theorems.hex_0b.hex_6c.Thm_GlobalTheory_OddBlock_ExpBinomial_pair_mul
import Theorems.hex_0b.hex_40.Thm_GlobalTheory_OddBlock_ExpBinomial_cayDet_isHomogeneous
import Theorems.hex_7c.hex_4a.Thm_GlobalTheory_OddBlock_ExpBinomial_aeval_cayDet
import Theorems.hex_1c.hex_b4.Thm_GlobalTheory_OddBlock_ExpBinomial_le_v_of_dvd
import Theorems.hex_b3.hex_b3.Thm_GlobalTheory_OddBlock_ExpBinomial_v_prod_factorial
import Theorems.hex_a1.hex_53.Thm_GlobalTheory_OddBlock_ExpBinomial_real_bound
import Theorems.hex_0e.hex_4d.Thm_GlobalTheory_BlockValue_Lead_pow
import Theorems.hex_72.hex_9f.Thm_GlobalTheory_BlockValue_Lead_prod
import Theorems.hex_1d.hex_77.Thm_GlobalTheory_BlockValue_OnlyIn_exp
import Theorems.hex_c8.hex_92.Thm_GlobalTheory_BlockValue_OnlyIn_pow
import Theorems.hex_bf.hex_76.Thm_GlobalTheory_BlockValue_OnlyIn_prod
import Theorems.hex_9e.hex_9d.Thm_GlobalTheory_DetPairingBound_cayDet_isHomogeneous
import Theorems.hex_3e.hex_c8.Thm_GlobalTheory_DetPowDegree_Good_pow
import Theorems.hex_95.hex_f2.Thm_GlobalTheory_T_det_frobenius_sub_pow_support_bounds
import Theorems.hex_e9.hex_a3.Thm_GlobalTheory_T_legendre_bounds_factorial_multiIndex_capelli
import Theorems.hex_2b.hex_12.Thm_GlobalTheory_T_weight_nonneg_exp_of_weight_ge_inv_prime_sub_one
import Theorems.hex_41.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_constantCoeff_exp
import Theorems.hex_b1.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh
noncomputable section
open GlobalTheory GlobalTheory.OddBlock GlobalTheory.OddBlock.ExpBinomial
namespace GlobalTheory.OddBlock.ExpBinomial
theorem _root_.solution :
  (∀ (C : Type) [Field C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (l : ℕ), l.Prime → v (l : C) = 1 → 5 ≤ l → ∀ (i E n₀ : ℕ), Odd i → (E : ℝ) = 1 + ((l : ℝ) ^ i - l) / ((l : ℝ) ^ 2 - 1) → ∀ h₁ : MvPowerSeries ((Fin n₀ × Fin n₀) ⊕ (Fin n₀ × Fin n₀)) C,
    (∀ α, (((1 / (l - 1)) - α.sum (fun j e => Sum.elim (fun _ => 1 / ((l : ℝ) ^ 2 - 1) + 3 / (8 * (l : ℝ) ^ i)) (fun _ => 1 / ((l : ℝ) ^ 2 - 1) + 1 / 2 - 1 / (8 * (l : ℝ) ^ i)) j * (e : ℝ)) : ℝ) : WithTop ℝ) ≤ v (MvPowerSeries.coeff α (h₁))) → (∀ α, MvPowerSeries.coeff α h₁ ≠ 0 → ∃ q, α (Sum.inr q) ≠ 0) →
    ∃ Q : ℕ → MvPolynomial (Fin n₀ × Fin n₀) C, Q 0 = 1 ∧ (∀ s, (Q s).IsHomogeneous (n₀ * (l ^ i * s))) ∧
      (∀ s : ℕ, 1 ≤ s → 1 ≤ n₀ → ∀ A, (((s : ℝ) / 8 - (n₀ : ℝ) ^ 2 * (Real.logb l (n₀ * s) + 1) : ℝ) : WithTop ℝ) ≤ v (MvPolynomial.coeff A (Q s))) ∧
      ∀ y : ℕ, (∑ A ∈ ((MvPolynomial.rename Sum.inl (cayDet n₀ C) ^ (l ^ i * y) * MvPolynomial.rename Sum.inr (cayDet n₀ C) ^ y : MvPolynomial ((Fin n₀ × Fin n₀) ⊕ (Fin n₀ × Fin n₀)) C)).support, MvPolynomial.coeff A ((MvPolynomial.rename Sum.inl (cayDet n₀ C) ^ (l ^ i * y) * MvPolynomial.rename Sum.inr (cayDet n₀ C) ^ y : MvPolynomial ((Fin n₀ × Fin n₀) ⊕ (Fin n₀ × Fin n₀)) C)) * (A.prod fun _ e => (e.factorial : C)) * MvPowerSeries.coeff A (PowerSeries.subst (((∑ q : Fin n₀ × Fin n₀, MvPolynomial.C (-((l : C) ^ E)⁻¹) * MvPolynomial.X (Sum.inl q) ^ (l ^ i) * MvPolynomial.X (Sum.inr q) : MvPolynomial ((Fin n₀ × Fin n₀) ⊕ (Fin n₀ × Fin n₀)) C) : MvPowerSeries ((Fin n₀ × Fin n₀) ⊕ (Fin n₀ × Fin n₀)) C) + h₁) (PowerSeries.exp C))) = (-((l : C) ^ E)⁻¹) ^ (n₀ * y) * ∑ s ∈ Finset.range (y + 1), (y.choose s : C) * (∑ A ∈ (cayDet n₀ C ^ (l ^ i * y)).support, MvPolynomial.coeff A (cayDet n₀ C ^ (l ^ i * y)) * (A.prod fun _ e => (e.factorial : C)) * MvPolynomial.coeff A (cayDet n₀ C ^ (l ^ i * y - l ^ i * s) * Q s))) := by
  intro C _ _ v l hl hv h5 i E n hi hE h₁ hw hz
  have hi1 : 1 ≤ i := hi.pos
  have hlC : (l : C) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
  have h0 : MvPowerSeries.constantCoeff h₁ = 0 := by
    by_contra h
    obtain ⟨q, hq⟩ := hz 0 (by simpa using h)
    simp at hq
  have hg := GlobalTheory.T.weight_nonneg_exp_of_weight_ge_inv_prime_sub_one C v l hl hv _ _ h₁ h0 hw
  have hg0 := ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.constantCoeff_exp h0
  set g := PowerSeries.subst h₁ (PowerSeries.exp C) with hgdef
  set ψ := MvPolynomial.map (Int.castRingHom C) (psi l (l ^ i) E n) with hψ
  refine ⟨fun s => homPart (n * (l ^ i * s)) (act g (ψ ^ s)), ?_,
    fun s => homPart_isHomogeneous _ _, ?_, ?_⟩
  · ext A
    have h1 : (1 : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) C) =
        MvPolynomial.monomial 0 1 := rfl
    simp only [pow_zero, mul_zero]
    rw [coeff_homPart, h1, act_monomial, MvPolynomial.coeff_one]
    by_cases hA : A = 0
    · subst hA
      have e : (Finsupp.sumFinsuppEquivProdFinsupp
          (0 : (Fin n × Fin n) ⊕ (Fin n × Fin n) →₀ ℕ)) = (0, 0) := by
        ext <;> simp
      have e' : (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, 0) :
          (Fin n × Fin n) ⊕ (Fin n × Fin n) →₀ ℕ) = 0 := by
        rw [← e, Equiv.symm_apply_apply]
      have e2 : MvPowerSeries.coeff 0 (slice g 0) = 1 := by
        change MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, 0)) g = 1
        rw [e']; simpa using hg0
      simp only [actMon, e]
      simpa using e2
    · rw [if_neg (Ne.symm hA), if_neg]
      intro h
      apply hA
      ext q
      exact (Finset.sum_eq_zero_iff.mp h) q (Finset.mem_univ _)
  · intro s hs hn A
    rw [coeff_homPart]
    split_ifs with hA
    swap
    · simp
    rw [act_eq, map_sum]
    refine v.map_le_sum fun m hm => ?_
    rw [hψ, ← map_pow] at hm ⊢
    obtain ⟨a1, a2, a3⟩ := GlobalTheory.T.det_frobenius_sub_pow_support_bounds l i E n s hl hi1 (psi l (l ^ i) E n) rfl m
      (MvPolynomial.support_map_subset _ _ hm)
    rw [actMon, LinearMap.map_smul, LinearMap.map_smul, MvPowerSeries.coeff_monomial_mul, smul_eq_mul, smul_eq_mul]
    split_ifs with hle
    swap
    · simp
    rw [one_mul, v.map_mul, v.map_mul, MvPolynomial.coeff_map, v_prod_factorial v hl hv]
    have b1 := le_v_of_dvd v hv a3
    have b2 := hg (Finsupp.sumFinsuppEquivProdFinsupp.symm
      (A - (Finsupp.sumFinsuppEquivProdFinsupp m).1, (Finsupp.sumFinsuppEquivProdFinsupp m).2))
    refine le_trans ?_ (add_le_add b1 (add_le_add le_rfl b2))
    rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
    have c1 : ∑ q, (A - (Finsupp.sumFinsuppEquivProdFinsupp m).1) q =
        l ^ i * ∑ q, m (Sum.inr q) := by
      have : ∑ q, (A - (Finsupp.sumFinsuppEquivProdFinsupp m).1) q + ∑ q, m (Sum.inl q) =
          ∑ q, A q := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        have := hle q
        simp only [Finsupp.fst_sumFinsuppEquivProdFinsupp, Finsupp.tsub_apply] at this ⊢
        omega
      rw [mul_assoc] at a2
      omega
    rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finsupp.sumFinsuppEquivProdFinsupp_symm_inl,
      Finsupp.sumFinsuppEquivProdFinsupp_symm_inr, ← Finset.mul_sum, ← Nat.cast_sum, c1,
      Finsupp.snd_sumFinsuppEquivProdFinsupp]
    have := real_bound (L := l ^ i) (E := E) h5 (Nat.one_le_pow _ _ hl.pos) (by push_cast; exact hE)
      hs hn a1 (padicValNat l (∏ j, (m (Sum.inr j)).factorial)) (by positivity) (fun hK => by
        have := (GlobalTheory.T.legendre_bounds_factorial_multiIndex_capelli l hl).2.1 (Fin n × Fin n) (fun j => m (Sum.inr j)) hK
        simpa [sq] using this)
    simpa only [Nat.cast_mul, Nat.cast_pow] using this
  · intro y
    have ha : MvPowerSeries.constantCoeff (((∑ q : Fin n × Fin n,
        MvPolynomial.C (-((l : C) ^ E)⁻¹) * MvPolynomial.X (Sum.inl q) ^ (l ^ i) *
          MvPolynomial.X (Sum.inr q) : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) C)) :
        MvPowerSeries ((Fin n × Fin n) ⊕ (Fin n × Fin n)) C) = 0 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
        ← MvPolynomial.constantCoeff_eq]
      simp
    have key := GlobalTheory.OddBlock.expShift C (Fin n × Fin n) (Fin n × Fin n)
      (fun j => MvPolynomial.C (-((l : C) ^ E)⁻¹) * MvPolynomial.X j ^ (l ^ i))
      (cayDet n C ^ (l ^ i * y)) (cayDet n C ^ y) g
    rw [map_pow (MvPolynomial.aeval _), aeval_cayDet C l (l ^ i) E n hlC, ← hψ] at key
    rw [ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.exp_add ha h0, ← hgdef]
    simp only [map_mul (MvPolynomial.rename Sum.inl), map_pow (MvPolynomial.rename Sum.inl),
      map_pow (MvPolynomial.rename Sum.inr), MvPolynomial.rename_C, MvPolynomial.rename_X] at key
    rw [key, ← map_pow (MvPolynomial.rename Sum.inl)]
    generalize hP : (MvPolynomial.C ((-((l : C) ^ E)⁻¹) ^ n) *
      (ψ + MvPolynomial.rename Sum.inl (cayDet n C ^ l ^ i))) ^ y = P
    refine Eq.trans (b := pair (cayDet n C ^ (l ^ i * y)) (act g P)) ?_ ?_
    · rw [act_eq, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [actMon, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        pair_apply]
      rfl
    rw [← hP, mul_pow, ← map_pow, ← pow_mul, MvPolynomial.C_mul', map_smul, map_smul, smul_eq_mul,
      add_pow, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsy : s ≤ y := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [← map_pow (MvPolynomial.rename Sum.inl), ← pow_mul, Nat.mul_sub, mul_comm _ ((y.choose s : ℕ) : MvPolynomial _ C),
      ← nsmul_eq_mul, map_nsmul, map_nsmul, nsmul_eq_mul, mul_comm (ψ ^ s), act_mul]
    congr 1
    refine pair_mul (d := n * (l ^ i * y - l ^ i * s)) ?_ ((cayDet_isHomogeneous n C).pow _) _
    have := (cayDet_isHomogeneous n C).pow (l ^ i * y)
    rwa [← mul_add, Nat.sub_add_cancel (Nat.mul_le_mul_left _ hsy)]
end GlobalTheory.OddBlock.ExpBinomial
