-- Prove2me | solution 2 for GlobalTheory.TrueTheta.idele_ideal_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:29:22.361007+00:00
-- url     : https://prove2.me/submissions/77088999-c530-4dce-b6cb-363c3c58d6b0

import Mathlib
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_5b.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FrameTransport
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorVacuumExactConstantEvenRank
import Definitions.hex_be.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterTrivialAtInertPrimes
import Definitions.hex_f1.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryExtension
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsWeilOfVacuum
import Definitions.hex_9e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddEqOfEven
import Definitions.hex_bd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSqMulGaussianLatticeTranslateEqShifted
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTwoTorsionCMPointAllConjugates
import Definitions.hex_d4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaVacuaConjugatesCmPoints
import Definitions.hex_d3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTaylorCoeffsAlgebraicAtComplexMultiplicatio
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_23.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeries
import Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationCommHeisenbergIntertwiner
import Definitions.hex_0e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaFunctionsAllLevelsClosure
import Definitions.hex_2a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLocalComponentUnitaryMatrix
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_31.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTriv
import Definitions.hex_96.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMovesOfSelfDual
import Theorems.hex_c4.hex_d5.Thm_GlobalTheory_TrueTheta_inc_inv_nat
import Theorems.hex_8a.hex_f1.Thm_GlobalTheory_TrueTheta_approxU
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e2.hex_3d.Thm_Formalism_HN_PlaceLattice_exists_denom
import Theorems.hex_23.hex_de.Thm_GlobalTheory_AdelicApprox_exists_denom
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_3a.hex_fc.Thm_GlobalTheory_HeckeVal_exists_denom
import Theorems.hex_84.hex_4f.Thm_GlobalTheory_HeckeVal_inc_mem_iff
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_IdealIdele_exists_idele_generator
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_4b.hex_6a.Thm_GlobalTheory_LevelPoints_natCast_mem
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_27.hex_65.Thm_GlobalTheory_ThetaStab_exists_denom
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.TrueTheta
namespace GlobalTheory.TrueTheta
theorem _root_.solution : ∀ (D : D7), (∀ (u v : (AE D)ˣ) (𝔞 𝔟 : IdE D), (∀ a, a ∈ 𝔞 ↔ ((u⁻¹ : (AE D)ˣ) : AE D) * inc D a ∈ OhE D) → (∀ a, a ∈ 𝔟 ↔ ((v⁻¹ : (AE D)ˣ) : AE D) * inc D a ∈ OhE D) → ∀ a, a ∈ 𝔞 * 𝔟 ↔ (((u * v)⁻¹ : (AE D)ˣ) : AE D) * inc D a ∈ OhE D) ∧ (∀ (u v : (AE D)ˣ), (∀ a, ((u⁻¹ : (AE D)ˣ) : AE D) * inc D a ∈ OhE D ↔ ((v⁻¹ : (AE D)ˣ) : AE D) * inc D a ∈ OhE D) → IntU D (u * v⁻¹)) ∧ (∀ 𝔞 : IdE D, N1 D 𝔞 → ∃ u : (AE D)ˣ, ∀ a, a ∈ 𝔞 ↔ ((u⁻¹ : (AE D)ˣ) : AE D) * inc D a ∈ OhE D) := by
  intro D
  refine ⟨fun u v 𝔞 𝔟 hu hv a => ⟨fun ha => ?_, fun ha => ?_⟩, ?_, ?_⟩
  · refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) fun x y hx hy => ?_
    · have := mul_mem ((hu x).1 hx) ((hv y).1 hy)
      rw [mul_inv, Units.val_mul, map_mul]
      convert this using 1
      ring
    · rw [map_add, mul_add]; exact add_mem hx hy
  · obtain ⟨k₁, hk₁, h₁⟩ := GlobalTheory.HeckeVal.exists_denom D ((u⁻¹ : (AE D)ˣ) : AE D)
    obtain ⟨k₂, hk₂, h₂⟩ := GlobalTheory.HeckeVal.exists_denom D (u : AE D)
    rw [mul_inv, Units.val_mul] at ha
    obtain ⟨b, s, hs, e1⟩ := approxU D u 1 (Nat.mul_pos hk₁ hk₂)
    obtain ⟨c, t, ht, e2⟩ := approxU D v (((u⁻¹ : (AE D)ˣ) : AE D) * ((v⁻¹ : (AE D)ˣ) : AE D) * inc D a)
      (Nat.mul_pos hk₁ hk₂)
    have hb : b ∈ 𝔞 := (hu b).2 (e1 ▸ add_mem (one_mem _) (mul_mem (natCast_mem _ _) hs))
    have hc : c ∈ 𝔟 := (hv c).2 (e2 ▸ add_mem ha (mul_mem (natCast_mem _ _) ht))
    have hk : (k₁ : D.host.E) ∈ 𝔞 := (hu _).2 (by rw [map_natCast, mul_comm]; exact h₁)
    have hr : (k₁ : D.host.E)⁻¹ * (a - b * c) ∈ 𝔟 := by
      rw [hv]
      have := neg_mem (mul_mem h₂ (add_mem (add_mem (mul_mem hs ha) ht) (mul_mem (natCast_mem _ (k₁ * k₂)) (mul_mem hs ht))))
      convert this using 1
      have h := inc_inv_nat D hk₁
      have h' := u.mul_inv
      have eb : inc D b = u * (1 + ((k₁ * k₂ : ℕ) : AE D) * s) := by rw [← e1, Units.mul_inv_cancel_left]
      rw [map_mul, map_sub, map_mul, mul_left_comm, mul_sub, mul_left_comm _ (inc D b), e2, eb]
      push_cast
      generalize ((u⁻¹ : (AE D)ˣ) : AE D) = u' at *
      generalize ((v⁻¹ : (AE D)ˣ) : AE D) = v' at *
      linear_combination (-(k₂ * u * (s * (u' * v' * inc D a) + t + k₁ * k₂ * (s * t)))) * h -
        inc D (k₁ : D.host.E)⁻¹ * v' * inc D a * h'
    have := add_mem (Submodule.mul_mem_mul hk hr) (Submodule.mul_mem_mul hb hc)
    rwa [mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hk₁.ne'), sub_add_cancel] at this
  · have key : ∀ u v : (AE D)ˣ, (∀ a, ((u⁻¹ : (AE D)ˣ) : AE D) * inc D a ∈ OhE D →
        ((v⁻¹ : (AE D)ˣ) : AE D) * inc D a ∈ OhE D) → ((u * v⁻¹ : (AE D)ˣ) : AE D) ∈ OhE D := by
      intro u v h
      obtain ⟨k, hk, h₁⟩ := GlobalTheory.HeckeVal.exists_denom D ((u * v⁻¹ : (AE D)ˣ) : AE D)
      obtain ⟨b, s, hs, e1⟩ := approxU D u 1 hk
      have eb : inc D b = u * (1 + (k : AE D) * s) := by rw [← e1, Units.mul_inv_cancel_left]
      have := sub_mem (h b (e1 ▸ add_mem (one_mem _) (mul_mem (natCast_mem _ _) hs))) (mul_mem h₁ hs)
      convert this using 1
      rw [eb, Units.val_mul]
      ring
    intro u v h
    refine ⟨key u v fun a => (h a).1, ?_⟩
    rw [mul_inv_rev, inv_inv]
    exact key v u fun a => (h a).2
  · rintro 𝔞 ⟨𝔟, -, hab⟩
    have hint : ∀ x ∈ 𝔞, ∀ y ∈ 𝔟, IsIntegral ℤ (x * y) := fun x hx y hy => by
      have := Submodule.mul_mem_mul hx hy
      rw [hab, Submodule.mem_one] at this
      obtain ⟨r, hr⟩ := this
      rw [← hr]; exact r.isIntegral_coe
    have h1 : (1 : D.host.E) ∈ 𝔞 * 𝔟 := by rw [hab, Submodule.mem_one]; exact ⟨1, map_one _⟩
    obtain ⟨a₀, ha₀, b₀, hb₀, h0⟩ : ∃ a ∈ 𝔞, ∃ b ∈ 𝔟, a * b ≠ 0 := by
      by_contra h
      push_neg at h
      exact one_ne_zero (Submodule.mul_induction_on (C := fun x => x = 0) h1 h fun x y hx hy => by rw [hx, hy, add_zero])
    have hb0 : b₀ ≠ 0 := right_ne_zero_of_mul h0
    let B : Ideal (𝓞 D.host.E) := Submodule.comap (LinearMap.toSpanSingleton (𝓞 D.host.E) D.host.E b₀⁻¹) 𝔞
    have hB : ∀ r : 𝓞 D.host.E, r ∈ B ↔ (r : D.host.E) * b₀⁻¹ ∈ 𝔞 := fun r => Iff.rfl
    have hBa : ∀ a ∈ 𝔞, ∃ r : 𝓞 D.host.E, r ∈ B ∧ (r : D.host.E) = a * b₀ := fun a ha => by
      refine ⟨⟨a * b₀, hint a ha b₀ hb₀⟩, (hB _).2 ?_, rfl⟩
      change a * b₀ * b₀⁻¹ ∈ 𝔞
      rwa [mul_inv_cancel_right₀ hb0]
    obtain ⟨y, y1, k, b, w, hb, hw, ey⟩ := GlobalTheory.IdealIdele.exists_idele_generator D B (fun h => by
      obtain ⟨r, hr, e⟩ := hBa a₀ ha₀
      rw [h, Ideal.mem_bot] at hr
      exact h0 (by rw [← e, hr]; rfl))
    refine ⟨y * (Units.map (inc D).toMonoidHom (Units.mk0 b₀ hb0))⁻¹, fun a => ?_⟩
    rw [mul_inv, inv_inv, Units.val_mul]
    change _ ↔ ((y⁻¹ : (AE D)ˣ) : AE D) * inc D b₀ * inc D a ∈ OhE D
    rw [mul_assoc, ← map_mul, mul_comm b₀]
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · obtain ⟨r, hr, e⟩ := hBa a ha
      rw [← e]; exact y1 r hr
    have hβ : ∀ β ∈ 𝔟, IsIntegral ℤ (β * a) := fun β hβ => by
      rw [← GlobalTheory.HeckeVal.inc_mem_iff]
      have : inc D (β * a) = (∑ i, inc D ((b i : D.host.E) * b₀⁻¹ * β) * w i) *
          (((y⁻¹ : (AE D)ˣ) : AE D) * inc D (a * b₀)) := by
        have e : ∑ i, inc D ((b i : D.host.E) * b₀⁻¹ * β) * w i = y * inc D (b₀⁻¹ * β) := by
          rw [ey, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, map_mul]; ring
        rw [e, mul_comm (y : AE D), mul_assoc, Units.mul_inv_cancel_left, ← map_mul]
        congr 1
        field_simp
      rw [this]
      exact mul_mem (sum_mem fun i _ => mul_mem ((GlobalTheory.HeckeVal.inc_mem_iff D _).2 (hint _ ((hB _).1 (hb i)) β hβ)) (hw i)) ha
    rw [← one_mul a]
    refine Submodule.mul_induction_on (C := fun x => x * a ∈ 𝔞) h1 (fun x hx β hβ' => ?_) fun x y hx hy => ?_
    · rw [mul_assoc, mul_comm]
      exact 𝔞.smul_mem (⟨_, hβ β hβ'⟩ : 𝓞 D.host.E) hx
    · rw [add_mul]; exact add_mem hx hy
end GlobalTheory.TrueTheta
