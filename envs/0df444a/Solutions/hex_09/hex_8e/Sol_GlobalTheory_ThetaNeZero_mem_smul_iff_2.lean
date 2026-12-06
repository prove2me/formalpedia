-- Prove2me | solution 2 for GlobalTheory.ThetaNeZero.mem_smul_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:20:24.461314+00:00
-- url     : https://prove2.me/submissions/ca426491-dd01-4430-849f-53238c62b234

import Mathlib
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_0d.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContDiffOfDifferentiableFd
import Definitions.hex_bf.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_L2NormFundamentalDomain
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_f4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockHxDifferentiable
import Definitions.hex_8f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaValueStandardLatticeEqClassicalThetaStatement
import Definitions.hex_cc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTorusOfSelfD
import Definitions.hex_3b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIntegralHarmonicNeZeroAndIsHomogeneous
import Definitions.hex_a9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaRuleExistsAndEval
import Definitions.hex_1a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAnalyticDataUnitFrameFramedPointStatement
import Definitions.hex_09.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaFunctionIsogenyRestrictionStatement
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_c9.hex_22.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemPerGrpOfIntegral
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_4f.hex_8c.Thm_GlobalTheory_Dict_EF_smul_left
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_1a.hex_c2.Thm_GlobalTheory_SW_TensLat_EF_swap
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.ThetaNeZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r) (x : Frame X.Ψ r)
variable {x}
namespace GlobalTheory.ThetaNeZero
theorem _root_.solution {L : Lt E r} (hL : SelfD X L) {M : ℕ} (hM : M ≠ 0) {P Q : Ideal (𝓞 E)}
    (cj : 𝓞 E → 𝓞 E) (hcj : ∀ a, ((cj a : 𝓞 E) : E) = cc (a : E)) (hPQ : Q * P = Ideal.span {(M : 𝓞 E)})
    (h1 : ∀ a ∈ P, cj a ∈ Q) (h2 : ∀ b ∈ Q, cj b ∈ P) {w : Fin r → E} (hw : w ∈ L) :
    (∀ u ∈ P • L, ∃ k : ℤ, EF X u w = M * k) ↔ w ∈ P • L := by
  have hME : (M : E) ≠ 0 := Nat.cast_ne_zero.2 hM
  have hMQ : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have hsm : ∀ (a : 𝓞 E) (u v : Fin r → E), EF X (a • u) v = EF X u (cj a • v) := fun a u v => by
    have := GlobalTheory.Dict.EF_smul_left (X := X) (a : E) u v
    rw [← hcj] at this
    exact this
  have hcc : ∀ a, cj (cj a) = a := fun a => RingOfIntegers.ext (by
    rw [hcj, hcj, cc, cc, IsCMField.complexConj_apply_apply])
  have hn : ∀ u v, EF X u (M • v) = M * EF X u v := fun u v => by
    exact (map_nsmul (EFBil X u) M v).trans (nsmul_eq_mul _ _)
  constructor
  · intro h
    have hb : ∀ b ∈ Q, ∃ u ∈ L, b • w = M • u := by
      intro b hb
      have e : b • w = M • ((M : E)⁻¹ • b • w) := by
        rw [← Nat.cast_smul_eq_nsmul E, smul_smul, mul_inv_cancel₀ hME, one_smul]
      refine ⟨_, (hL.2 _).2 fun y hy => ?_, e⟩
      obtain ⟨k, hk⟩ := h _ (Submodule.smul_mem_smul (h2 b hb) hy)
      rw [hsm, hcc, e, hn] at hk
      exact ⟨-k, by rw [TensLat.EF_swap, mul_left_cancel₀ hMQ hk, Int.cast_neg]⟩
    have hall : ∀ t ∈ Q * P, ∃ u ∈ P • L, t • w = M • u := by
      intro t ht
      refine Submodule.mul_induction_on ht (fun b hb' a ha => ?_) ?_
      · obtain ⟨u, hu, e⟩ := hb b hb'
        exact ⟨a • u, Submodule.smul_mem_smul ha hu, by rw [mul_comm, mul_smul, e, smul_comm]⟩
      · rintro s t ⟨u, hu, e⟩ ⟨u', hu', e'⟩
        exact ⟨u + u', add_mem hu hu', by rw [add_smul, e, e', smul_add]⟩
    obtain ⟨u, hu, e⟩ := hall M (hPQ ▸ Ideal.mem_span_singleton_self _)
    rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul E, ← Nat.cast_smul_eq_nsmul E] at e
    rwa [smul_right_injective _ hME e]
  · intro hwP u hu
    refine Submodule.smul_induction_on hu (fun a ha y hy => ?_) ?_
    · have h3 : cj a • w ∈ (Q * P) • L := by
        rw [mul_smul]
        exact Submodule.smul_mem_smul (h1 a ha) hwP
      rw [hPQ, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h3
      obtain ⟨t, ht, e⟩ := h3
      obtain ⟨k, hk⟩ := (hL.2 y).1 hy t ht
      exact ⟨k, by rw [hsm, ← e, Nat.cast_smul_eq_nsmul, hn, hk]⟩
    · rintro s t ⟨k, hk⟩ ⟨k', hk'⟩
      refine ⟨k + k', ?_⟩
      have := LinearMap.map_add₂ (EFBil X) s t w
      change EF X (s + t) w = EF X s w + EF X t w at this
      rw [this, hk, hk']
      push_cast
      ring
end GlobalTheory.ThetaNeZero
