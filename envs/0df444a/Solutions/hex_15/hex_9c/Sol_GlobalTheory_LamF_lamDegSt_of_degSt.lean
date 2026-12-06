-- Prove2me | solution 1 for GlobalTheory.LamF.lamDegSt_of_degSt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:41:40.119263+00:00
-- url     : https://prove2.me/submissions/c0fd611f-6644-4102-aa7f-0bf0c5975add

import Mathlib
import Definitions.hex_fb.hex_eb.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ConclusionsAtIdentity
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_ee.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmHostRootNegDiscriminantNeNegSelf
import Definitions.hex_a8.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NormalisedDegreeCmEigenLineEqStatement
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmLieLineDegreeOfEigenLineDegreeFormula
import Theorems.hex_bd.hex_8a.Thm_GlobalTheory_LamF_labK_spec
import Theorems.hex_e7.hex_17.Thm_GlobalTheory_T_normalisedDegree_cmEigenLine_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
open GlobalTheory GlobalTheory.LamF
theorem solution : DegSt → ThetaUnifAV → Out.Laws → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [NeZero H.d] (χ : DirichletCharacter ℂ H.d), IsKroneckerChar χ → LamDegSt H (logOm E χ).re := by
  intro hD hU hL E _ _ _ H _ χ hχ _ l c hstar nΨ n' f o La ho
  obtain ⟨-, -, -, -, hΨ, h', -, -, -, tΨ, t', -, -, -, -, -, vΨ, v', -⟩ := ho
  obtain ⟨hb, -, -, ρ, hρ, h1, h2, -⟩ := labK_spec E H l c o.K₁
  exact ⟨fun k => GlobalTheory.T.normalisedDegree_cmEigenLine_eq hD hU hL E H χ hχ hstar o.K₁ o.AΨ o.oaΨ o.xΨ o.φΨg (psiSet H) o.τΨ (labK c o.K₁) ρ
      hΨ hb.1 hρ h1 tΨ k _ (vΨ k),
    fun k => GlobalTheory.T.normalisedDegree_cmEigenLine_eq hD hU hL E H χ hχ hstar o.K₁ o.A' o.oa' o.x' o.φ'g (psiSet H)ᶜ o.τ' (labK c o.K₁) (-ρ)
      h' hb.1 (by rw [neg_sq, hρ]) h2 t' k _ (v' k)⟩
