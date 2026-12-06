-- Prove2me | Definitions.hex_6a.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_UnitaryDescent_DescentUnitaryOfUnit
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_UnitaryDescent_DescentUnitaryOfUnit
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T20:09:46.971842+00:00
-- url     : https://prove2.me/theorems/6a0742aa-dca5-57a0-9158-381780bd8d80
-- title:
--   Descent Unitary Of Unit
-- statement:
--   Definitions and structural lemmas for Descent Unitary Of Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/UnitaryDescent/DescentUnitaryOfUnit.lean

import Definitions.hex_2b.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_UnitaryDescent_NTDescent
import Definitions.hex_70.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramifiedNonsplitExistsConjInvolutionUniformiseStatement
import Definitions.hex_f7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetOfGLintDoubleCoset
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.UG UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Desc
def UpperTheory.V.Lit.NTDescentU : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E],
    (∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E)) w.asIdeal) →
    ∀ (p : ℕ), p.Prime → ∀ S : Set (HeightOneSpectrum (𝓞 (maximalRealSubfield E))), S.Finite →
      (∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 (maximalRealSubfield E)) ∈ S → IsSplitAt w) →
      (∀ w : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ w.asIdeal → w.under (𝓞 (maximalRealSubfield E)) ∈ S) →
    ∀ n : ℕ, 1 ≤ n → ∀ z : E, IsZeta n z →
      (∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 (maximalRealSubfield E)) ∉ S → ¬ IsSplitAt w → w.valuation E z = 1) →
    ∀ wt : HeightOneSpectrum (𝓞 (maximalRealSubfield E)) → HeightOneSpectrum (𝓞 E),
      (∀ v, (wt v).under (𝓞 (maximalRealSubfield E)) = v) →
    ∀ g : ∀ v, GL (Fin n) ((wt v).adicCompletion E), (∀ v, IsIota z (wt v) (g v)) →
    ∀ π : CuspSub E n, (CG.mk π).IsRegAlg → GlobalTheory.ContraPair.DualIsConj π →
      (∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 (maximalRealSubfield E)) ∉ S → ∃ B, (CG.mk π).HasSat w B) →
      ∃ σ : Submodule ℂ (UA E n → ℂ), IsAutRepU σ ∧ (∀ v, v ∉ S → FixedIota σ (wt v) (g v)) ∧
        (∀ w, IsSplitAt w → ∀ τ, π.IsLocComp w τ → IsCompAlong σ (locU n w) ((cLoc w).comp (locU n w).subtype) τ.ρ) ∧
        ∀ φ : E →+* ℂ, ∃ lam, HasWeightAt σ φ lam ∧ π.HasInfChar φ (infOfWeight lam)


