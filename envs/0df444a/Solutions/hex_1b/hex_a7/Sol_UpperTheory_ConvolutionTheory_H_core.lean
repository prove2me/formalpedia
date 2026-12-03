-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.H.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:11:07.783273+00:00
-- url     : https://prove2.me/submissions/86070353-374a-4a06-94bc-a087f0dccd0a

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
import Definitions.hex_0f.hex_27.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SandId
import Definitions.hex_cd.hex_12.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SatAvg
import Definitions.hex_22.hex_09.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_ThPMul
import Definitions.hex_fc.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_GapDom
import Definitions.hex_bb.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_VandSum
import Definitions.hex_5b.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_CvSmulRight
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_77.hex_d0.Thm_GroundTheory_Automorphic_Spherical_eq_of_forall_evalAt
import Theorems.hex_86.hex_74.Thm_GroundTheory_Automorphic_Spherical_evalAt_single
import Theorems.hex_10.hex_01.Thm_GroundTheory_Automorphic_Spherical_monomialChar_add
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_af.hex_9f.Thm_GroundTheory_Automorphic_indicator_mem_locallyConstantCompactSupport
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_28.hex_c7.Thm_UpperTheory_ConvolutionTheory_H_gapDom
import Theorems.hex_1d.hex_3d.Thm_UpperTheory_ConvolutionTheory_H_sandId
import Theorems.hex_c1.hex_ea.Thm_UpperTheory_ConvolutionTheory_H_satAvg
import Theorems.hex_ba.hex_fc.Thm_UpperTheory_ConvolutionTheory_H_thPMul
import Theorems.hex_d4.hex_59.Thm_UpperTheory_ConvolutionTheory_H_vandSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply


section
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H
section SlopeTestRemainingChoices
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (μ : Measure G) [μ.IsHaarMeasure]
private theorem cv_assoc {a b c : G → ℂ} (ha : a ∈ locallyConstantCompactSupport G ℂ ℂ)
    (hb : b ∈ locallyConstantCompactSupport G ℂ ℂ) (hc : c ∈ locallyConstantCompactSupport G ℂ ℂ) :
    groupConv μ (groupConv μ a b) c = groupConv μ a (groupConv μ b c) :=
  congrArg (fun x : HeckeAlgebra μ => (x : G → ℂ))
    (mul_assoc (HeckeAlgebra.mk μ a ha) (HeckeAlgebra.mk μ b hb) (HeckeAlgebra.mk μ c hc))
private theorem cv_smul_left (c : ℂ) (a b : G → ℂ) : groupConv μ (c • a) b = c • groupConv μ a b := by
  funext x
  simp only [groupConv, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
private theorem cv_smul_right (c : ℂ) (a b : G → ℂ) : groupConv μ a (c • b) = c • groupConv μ a b := by
  funext x
  simp only [groupConv, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]
private theorem cv_sum_right {ι : Type*} (S : Finset ι) {a : G → ℂ} {b : ι → G → ℂ}
    (ha : a ∈ locallyConstantCompactSupport G ℂ ℂ)
    (hb : ∀ i ∈ S, b i ∈ locallyConstantCompactSupport G ℂ ℂ) :
    groupConv μ a (∑ i ∈ S, b i) = ∑ i ∈ S, groupConv μ a (b i) := by
  funext x
  simp only [groupConv, Finset.sum_apply, Finset.mul_sum]
  exact integral_finsetSum _ fun i hi => integrable_mul_of_mem ha
    ((hb i hi).1.continuous.comp (continuous_inv.mul continuous_const))
private theorem cv_sum_left {ι : Type*} (S : Finset ι) {a : G → ℂ} {b : ι → G → ℂ}
    (ha : a ∈ locallyConstantCompactSupport G ℂ ℂ)
    (hb : ∀ i ∈ S, b i ∈ locallyConstantCompactSupport G ℂ ℂ) :
    groupConv μ (∑ i ∈ S, b i) a = ∑ i ∈ S, groupConv μ (b i) a := by
  funext x
  simp only [groupConv, Finset.sum_apply, Finset.sum_mul]
  exact integral_finsetSum _ fun i hi => integrable_mul_of_mem (hb i hi)
    (ha.1.continuous.comp (continuous_inv.mul continuous_const))
end SlopeTestRemainingChoices
section Aux2
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
private theorem P2M_CvSmulRight_oneK_mem : oneK F n ∈ locallyConstantCompactSupport (GL (Fin n) F) ℂ ℂ :=
  indicator_mem_locallyConstantCompactSupport (isCompact_integralGL F n) (isOpen_integralGL F n) 1
variable [MeasurableSpace (GL (Fin n) F)] (μ : Measure (GL (Fin n) F))
private theorem thP_monomial (a : Fin n → ℤ) : thP μ (monomial a) = th μ a := by
  unfold thP
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by exact zero_smul _ _), one_smul]
private theorem dom_monomial {a : Fin n → ℤ} (ha : Antitone a) : Dom (monomial a) := by
  intro b hb
  rw [AddMonoidAlgebra.coeff_single] at hb
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hb)]
  exact ha
end Aux2
section Aux3
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
  [MeasurableSpace (GL (Fin n) F)] (μ : Measure (GL (Fin n) F))
private theorem theta_sum₂ {ι : Type*} (S : Finset ι) (c : ι → ℂ) (y : ι → LaurentRing n) :
    thP μ (∑ i ∈ S, c i • y i) = ∑ i ∈ S, c i • thP μ (y i) := by
  have h : ∀ r : LaurentRing n, thP μ r = Finsupp.linearCombination ℂ (th μ) r.coeff := fun r => rfl
  simp only [h, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul, map_sum, map_smul]
variable [BorelSpace (GL (Fin n) F)] [μ.IsHaarMeasure]
private theorem oneK_eq (hK : μ (integralGL F n : Set (GL (Fin n) F)) = 1) :
    oneK F n = (HeckeAlgebra.idem μ (isCompact_integralGL F n) (isOpen_integralGL F n) : HeckeAlgebra μ) := by
  funext x
  rw [HeckeAlgebra.idem_apply, Measure.real, hK]
  simp [oneK, Set.indicator]
private theorem oneK_mul (hK : μ (integralGL F n : Set (GL (Fin n) F)) = 1) :
    groupConv μ (oneK F n) (oneK F n) = oneK F n := by
  rw [oneK_eq μ hK]
  exact congrArg (fun x : HeckeAlgebra μ => (x : GL (Fin n) F → ℂ))
    (HeckeAlgebra.isIdempotentElem_idem (μ := μ) (isCompact_integralGL F n) (isOpen_integralGL F n)).eq
end Aux3
end

set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H
namespace UpperTheory.ConvolutionTheory.H
theorem _root_.solution :
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
      [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)] (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure], μ (integralGL F n : Set (GL (Fin n) F)) = 1 →
      ∃ ν : Fin n → ℤ, ∀ r : LaurentRing n, Dom r → ∀ h : SphericalHecke μ (F := F) (n := n),
        satakeTransform μ h = symSum (monomial ν * dPol n ((qF F : ℂ))⁻¹ * r) →
        (thP μ (monomial ν * dPol n ((qF F : ℂ))⁻¹ * r) - fun x => (h : HeckeAlgebra μ) x) ∈ comm μ := by
  intro F _ _ _ _ n _ _ μ _ hK
  set t : ℂ := ((qF F : ℂ))⁻¹
  obtain ⟨ν₁, ν₂, h₁, h₂, hid⟩ := sandId F n μ hK
  refine ⟨ν₁ + ν₂, fun r hr h hh => ?_⟩
  have hν₁ : Antitone ν₁ := fun i j hij => by
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    · have := h₁ i j hij
      omega
  have g₁ := gapDom n ν₁ h₁
  have g₂ := gapDom n ν₂ h₂
  have g₃ := gapDom n _ (g₂.2.2 ν₁ hν₁)
  have hth : ∀ a : Fin n → ℤ, Antitone a → th μ a ∈ locallyConstantCompactSupport (GL (Fin n) F) ℂ ℂ :=
    fun a ha => by
      have := thPMul F n μ _ _ (dom_monomial ha) (dom_monomial ha)
      rw [thP_monomial] at this
      exact this.2.1
  have hr' := (thPMul F n μ _ _ hr hr).2.1
  have hv : ∑ S ∈ (pairs n).powerset, sgS S • monomial (eL S + eR S) = dPol n 1 :=
    eq_of_forall_evalAt fun z => by
      have := vandSum n z 1 1
      simp only [Equiv.Perm.coe_one, Function.comp_id, if_true] at this
      rw [← this, map_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [map_smul, evalAt_single, one_mul, monomialChar_add, smul_eq_mul]
  have hD1 : Dom (monomial (ν₁ + ν₂) * r * dPol n 1) := by
    rw [mul_right_comm]
    exact (thPMul F n μ _ _ (g₃.2.1 1) hr).1
  have hsat := satAvg F n μ hK (monomial (ν₁ + ν₂) * r) hD1 h (by rw [hh, mul_right_comm])
  let C : Finset (Fin n × Fin n) → LaurentRing n := fun S => monomial (ν₂ + eR S) * (r * monomial (ν₁ + eL S))
  have hA : ∀ S ∈ (pairs n).powerset, Dom (r * monomial (ν₁ + eL S)) := fun S hS =>
    (thPMul F n μ _ _ hr (dom_monomial (g₁.1 S hS).1)).1
  have hC : ∀ S ∈ (pairs n).powerset, thP μ (C S) ∈ locallyConstantCompactSupport (GL (Fin n) F) ℂ ℂ := fun S hS =>
    have := (thPMul F n μ _ _ (dom_monomial (g₂.1 S hS).2) (hA S hS)).1
    (thPMul F n μ _ _ this this).2.1
  have hCs : monomial (ν₁ + ν₂) * r * dPol n 1 = ∑ S ∈ (pairs n).powerset, sgS S • C S := by
    rw [← hv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [C, monomial_add, mul_smul_comm]
    congr 1
    ring
  have e1 : thP μ (monomial (ν₁ + ν₂) * dPol n t * r) = vPoly n t • ∑ S ∈ (pairs n).powerset,
      sgS S • groupConv μ (groupConv μ (thP μ (r * monomial (ν₁ + eL S))) (oneK F n)) (th μ (ν₂ + eR S)) := by
    rw [mul_comm _ r, ← (thPMul F n μ _ _ hr (g₃.2.1 t)).2.2.2, ← hid, cv_smul_right]
    congr 1
    unfold sand
    rw [cv_sum_right μ _ hr' fun S hS => Submodule.smul_mem _ _ (groupConv_mem μ (hth _ (g₁.1 S hS).1)
      (groupConv_mem μ P2M_CvSmulRight_oneK_mem (hth _ (g₂.1 S hS).2)))]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [cv_smul_right, ← cv_assoc μ hr' (hth _ (g₁.1 S hS).1) (groupConv_mem μ P2M_CvSmulRight_oneK_mem (hth _ (g₂.1 S hS).2)),
      ← (thPMul F n μ _ _ hr (dom_monomial (g₁.1 S hS).1)).2.2.2, thP_monomial,
      cv_assoc μ (groupConv_mem μ hr' (hth _ (g₁.1 S hS).1)) P2M_CvSmulRight_oneK_mem (hth _ (g₂.1 S hS).2)]
  rw [e1, ← hsat, hCs, theta_sum₂, cv_sum_left μ _ P2M_CvSmulRight_oneK_mem fun S hS => Submodule.smul_mem _ _ (hC S hS),
    cv_sum_right μ _ P2M_CvSmulRight_oneK_mem fun S hS => groupConv_mem μ (Submodule.smul_mem _ _ (hC S hS)) P2M_CvSmulRight_oneK_mem,
    ← smul_sub, ← Finset.sum_sub_distrib]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun S hS => ?_)
  rw [cv_smul_left, cv_smul_right, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  have hAm := (thPMul F n μ _ _ (hA S hS) (hA S hS)).2.1
  have hAK := groupConv_mem μ hAm (P2M_CvSmulRight_oneK_mem (F := F) (n := n))
  have hCK := groupConv_mem μ (hC S hS) (P2M_CvSmulRight_oneK_mem (F := F) (n := n))
  have m1 : groupConv μ (th μ (ν₂ + eR S)) (groupConv μ (thP μ (r * monomial (ν₁ + eL S))) (oneK F n)) -
      groupConv μ (groupConv μ (thP μ (r * monomial (ν₁ + eL S))) (oneK F n)) (th μ (ν₂ + eR S)) ∈ comm μ := by
    rw [th, cv_smul_left, cv_smul_right, ← smul_sub]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, Or.inr ⟨_, (g₂.1 S hS).2, rfl⟩, hAK, rfl⟩)
  have m2 : groupConv μ (oneK F n) (groupConv μ (thP μ (C S)) (oneK F n)) -
      groupConv μ (groupConv μ (thP μ (C S)) (oneK F n)) (oneK F n) ∈ comm μ :=
    Submodule.subset_span ⟨_, _, Or.inl rfl, hCK, rfl⟩
  rw [cv_assoc μ (hC S hS) P2M_CvSmulRight_oneK_mem P2M_CvSmulRight_oneK_mem, oneK_mul μ hK] at m2
  rw [← cv_assoc μ (hth _ (g₂.1 S hS).2) hAm P2M_CvSmulRight_oneK_mem, ← thP_monomial μ (ν₂ + eR S),
    (thPMul F n μ _ _ (dom_monomial (g₂.1 S hS).2) (hA S hS)).2.2.2, thP_monomial] at m1
  have := Submodule.neg_mem _ (Submodule.add_mem _ m1 m2)
  convert this using 1
  simp only [C]
  abel
end UpperTheory.ConvolutionTheory.H
