-- Prove2me | solution 1 for GlobalTheory.LieHt.SemiFib.exists_isRho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:21:07.214064+00:00
-- url     : https://prove2.me/submissions/2e79ad57-68b8-4892-81a3-02ee5f87076b

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_13.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLeastHermLength
import Theorems.hex_56.hex_e9.Thm_GlobalTheory_LieHt_SemiFib_exists_isUnif_posDef
import Theorems.hex_6e.hex_e0.Thm_GlobalTheory_LieHt_SemiFib_exists_isLeast_hermLength
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.LieHt GlobalTheory.LieHt.SemiFib
variable {K : Type} [Field K] [NumberField K] (F : SemiFib K)
namespace GlobalTheory.LieHt.SemiFib
theorem _root_.solution (hg : 0 < F.P₀.g) : ∃ ρ : (K →+* ℂ) → ℝ, F.IsRho ρ ∧ ∀ σ, 0 < ρ σ := by
  have key : ∀ s : K →+* ℂ, ∃ t : ℝ, 0 < t ∧ ∃ (Λ : Submodule ℤ (Fin F.P₀.g → ℂ)) (Hm : Matrix (Fin F.P₀.g) (Fin F.P₀.g) ℂ)
      (W : Fin F.P₀.g → Fin F.P₀.g → ℂ), F.IsUnif s Λ Hm W ∧
        IsLeast {t | ∃ z ∈ Λ, z ≠ 0 ∧ t = √(hermForm Hm z z).re} t := fun s => by
    obtain ⟨Λ, Hm, W, hU, -⟩ := F.exists_isUnif_posDef s
    obtain ⟨Q, e, ψ, v', u, χ, hP, hΛ, hA, -⟩ := id hU
    subst hΛ
    haveI := u.discrete
    obtain ⟨t, ht, hpos⟩ := exists_isLeast_hermLength hg u.Λ u.full hA.2.1
    exact ⟨t, hpos, u.Λ, Hm, W, hU, ht⟩
  choose ρ hρ H using key
  exact ⟨ρ, fun s => H s, hρ⟩
end GlobalTheory.LieHt.SemiFib
