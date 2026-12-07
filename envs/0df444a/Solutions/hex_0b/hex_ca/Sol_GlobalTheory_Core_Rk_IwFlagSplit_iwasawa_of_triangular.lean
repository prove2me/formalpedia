-- Prove2me | solution 1 for GlobalTheory.Core.Rk.IwFlagSplit.iwasawa_of_triangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T20:57:07.728952+00:00
-- url     : https://prove2.me/submissions/be694c67-da02-4105-883b-051affbef9d9

import Mathlib
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PrinInf
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsThetaFam
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_c5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaBlockTriangular
import Definitions.hex_f2.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabiliserSplitPlace
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_5e.hex_9f.Thm_GlobalTheory_AdelicU_GLint_eq_KO_and_princ_eq_KOne
import Theorems.hex_a0.hex_c4.Thm_GlobalTheory_AdelicU_exists_isSplitBasis
import Theorems.hex_87.hex_61.Thm_GlobalTheory_AdelicU_splitHom_splitEquivIn_symm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_07.hex_9b.Thm_GlobalTheory_SplitWeil_iwasawa_blockTriangular
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.IwFlagSplit
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open Formalism.UG (bc GLint)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)} {ρ s : Type} [Fintype ρ] [Fintype s] [DecidableEq ρ]
  [DecidableEq s]
namespace GlobalTheory.Core.Rk.IwFlagSplit
theorem _root_.solution (h : IsCMExt F E σ) (hJ : IsHermND σ J) (τ : E →ₐ[F] Fv F v)
    (L : Submodule (𝓞 E) (Fin n → E)) [Submodule.IsLattice E L] (hL : IsSelfDualAt σ J L v) (Q : Subgroup (GLoc σ J v))
    (B : GL (Fin n) (Fv F v)) (lv : Fin n → ℕ)
    (hQ : ∀ g : GLoc σ J v, (B⁻¹ * splitHom σ J τ g * B).1.BlockTriangular lv → g ∈ Q) (y : GLoc σ J v) :
    ∃ q k : GLoc σ J v, q ∈ Q ∧ k ∈ stabLoc σ J L v ∧ y = q * k := by
  obtain ⟨β, hβ⟩ := exists_isSplitBasis τ L h
  have iw : ∀ x : GL (Fin n) (Fv F v), ∃ q ∈ Q, ∃ k ∈ stabLoc σ J L v,
      x * β = splitHom σ J τ q * B * β⁻¹ * splitHom σ J τ k * β := fun x => by
    letI := GlobalTheory.LocalData.complRel v
    haveI := GlobalTheory.LocalData.isLocalField v
    obtain ⟨b, hb, w, hw, e⟩ := GlobalTheory.SplitWeil.iwasawa_blockTriangular (Fv F v) (Fin n) lv (B⁻¹ * x * β)
    rw [← (GLint_eq_KO_and_princ_eq_KOne v n).1] at hw
    refine ⟨(splitEquivIn h hJ τ B).symm b, hQ _ ?_, (splitEquivIn h hJ τ β).symm w,
      (mem_stabLoc_iff_GLint h hJ hL hβ).2 ?_, ?_⟩
    · rwa [← splitEquivIn_apply h hJ, ContinuousMulEquiv.apply_symm_apply]
    · rwa [ContinuousMulEquiv.apply_symm_apply]
    · rw [splitHom_splitEquivIn_symm, splitHom_splitEquivIn_symm]
      calc x * β = B * (B⁻¹ * x * β) := by group
        _ = _ := by rw [e]; group
  obtain ⟨q₀, hq₀, k₀, hk₀, e₀⟩ := iw 1
  obtain ⟨q₁, hq₁, k₁, hk₁, e₁⟩ := iw (splitHom σ J τ y)
  refine ⟨q₁ * q₀⁻¹, k₀⁻¹ * k₁, mul_mem hq₁ (inv_mem hq₀), mul_mem (inv_mem hk₀) hk₁, splitHom_injective h hJ τ ?_⟩
  rw [mul_left_inj] at e₀ e₁
  rw [e₁, map_mul, map_mul, map_mul, map_inv, map_inv]
  generalize splitHom σ J τ q₀ = a₀, splitHom σ J τ q₁ = a₁, splitHom σ J τ k₀ = c₀, splitHom σ J τ k₁ = c₁ at e₀ ⊢
  rw [eq_inv_of_mul_eq_one_right e₀.symm]
  group
end GlobalTheory.Core.Rk.IwFlagSplit
