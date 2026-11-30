-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_proof_2931dd1864c9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:24:21.444285+00:00
-- url     : https://prove2.me/submissions/ca5c4dd9-af22-4f6c-877c-4f3178ff0086

import Mathlib
import Definitions.hex_0e.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomCharpolyForms
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
import Theorems.hex_ef.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_ne_zero_of_generic_5326028a3b37
import Theorems.hex_23.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_adjoin_ratios_eq_132be1164916
import Theorems.hex_58.hex_23.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_isIntegrallyClosed_chart_01fc0143be1d
import Theorems.hex_12.hex_34.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_exists_form_of_charts_44cf060c9a32
import Theorems.hex_9d.hex_20.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_coeff_mul_pow_mem_2b5e66dd02c3
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open DehomCharpolyForms
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace DehomCharpolyForms
theorem _root_.solution : DehomCharpolyForms.Statement := by
  intro Ω _ _ D l P _ hP hgen j m u hu
  classical
  have hl := ne_zero_of_generic hgen
  have hPk : ∀ k, P = IntermediateField.adjoin ℚ (Set.range fun i => l i / l k) := fun k =>
    hP.trans (adjoin_ratios_eq hl k)
  set n := Module.finrank P Ω with hn
  set f := LinearMap.charpoly (Algebra.lmul P Ω u) with hf
  have hmem : ∀ i ≤ n, ∀ k, ((f.coeff (n - i) : P) : Ω) * (l j / l k) ^ (i * m) ∈
      Algebra.adjoin ℚ (Set.range fun i' => l i' / l k) := by
    intro i hi k
    have hsP : (l j / l k) ^ m ∈ P := by
      have h1 : l j / l k ∈ {x : Ω | ∃ i k, l k ≠ 0 ∧ x = l i / l k} := ⟨j, k, hl k, rfl⟩
      rw [hP]
      exact pow_mem (IntermediateField.subset_adjoin ℚ _ h1) m
    have hs0 : (⟨(l j / l k) ^ m, hsP⟩ : ↥P) ≠ 0 := fun h =>
      pow_ne_zero m (div_ne_zero (hl j) (hl k)) (congrArg Subtype.val h)
    have hint : IsIntegral (Algebra.adjoin ℚ (Set.range fun i' => l i' / l k))
        (((⟨(l j / l k) ^ m, hsP⟩ : ↥P) : Ω) * u) := by
      rw [mul_comm]
      exact (mem_integralClosure_iff _ _).mp (hu k)
    have := isIntegrallyClosed_chart hgen k
    have key := coeff_mul_pow_mem _ P (hPk k) u _ hs0 hint (n - i)
    rw [Nat.sub_sub_self hi] at key
    have e : (l j / l k) ^ (i * m) = ((l j / l k) ^ m) ^ i := by rw [← pow_mul, mul_comm]
    rw [e]
    exact key
  have hc : ∀ i ≤ n, ∃ c : MvPolynomial (Fin (D + 1)) ℚ, c.IsHomogeneous (i * m) ∧
      aeval (fun i' => l i' / l j) c = ((f.coeff (n - i) : P) : Ω) := fun i hi =>
    exists_form_of_charts hgen j (i * m) _ (hmem i hi)
  choose! c hchom hceval using hc
  have hmon : f.Monic := LinearMap.charpoly_monic _
  have hdeg : f.natDegree = n := LinearMap.charpoly_natDegree _
  have heval : ∀ i ≤ n, aeval (fun i' => l i' / l j) (if i = 0 then 1 else c i) = ((f.coeff (n - i) : P) : Ω) := by
    intro i hi
    split_ifs with h
    · subst h
      rw [map_one, Nat.sub_zero, ← hdeg, hmon.coeff_natDegree, IntermediateField.coe_one]
    · exact hceval i hi
  refine ⟨fun i => if i = 0 then 1 else c i, by simp, ?_, ?_, ?_⟩
  · intro i hi
    dsimp only
    split_ifs with h
    · subst h
      simpa using isHomogeneous_one (σ := Fin (D + 1)) (R := ℚ)
    · exact hchom i hi
  · conv_lhs => rw [f.as_sum_range_C_mul_X_pow, hdeg]
    rw [Polynomial.map_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [heval i hi', Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      show n + 1 - 1 - i = n - i by omega]
    rfl
  · intro hu0 hcn
    have hn0 : n ≠ 0 := Module.finrank_pos.ne'
    have h0 : ((f.coeff 0 : P) : Ω) = 0 := by
      have hcn' : c n = 0 := by simpa [hn0] using hcn
      have := heval n le_rfl
      rw [if_neg hn0, hcn', map_zero, Nat.sub_self] at this
      exact this.symm
    have hdet := LinearMap.det_eq_sign_charpoly_coeff (Algebra.lmul P Ω u)
    rw [← Algebra.norm_apply, ← hf] at hdet
    have hN : Algebra.norm P u ≠ 0 := Algebra.norm_ne_zero_iff.mpr hu0
    apply hN
    rw [hdet, show f.coeff 0 = 0 from Subtype.ext h0, mul_zero]
end DehomCharpolyForms
end GroundTheory.Heights₂.Heights.HilbertSamuel
