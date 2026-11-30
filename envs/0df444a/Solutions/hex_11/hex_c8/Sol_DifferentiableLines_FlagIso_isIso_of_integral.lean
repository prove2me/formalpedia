-- Prove2me | solution 1 for DifferentiableLines.FlagIso.isIso_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:20:03.50387+00:00
-- url     : https://prove2.me/submissions/745fb41e-2dc8-4d62-98c1-2810f65bfd1f

import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MulLeftCompOfPullbackPointEquivMul
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_bb.hex_83.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_IsIsoOfIntegral
import Theorems.hex_0e.hex_a1.Thm_DifferentiableLines_FlagIso_isIso_restrict
import Theorems.hex_84.hex_17.Thm_GlobalTheory_isIso_of_isProper_of_quasiFinite_of_birational


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open DifferentiableLines DifferentiableLines.FlagIso
namespace DifferentiableLines.FlagIso
theorem _root_.solution {X Z : Scheme.{0}} (f : X ⟶ Z) [IsProper f] [LocallyQuasiFinite f] [IsReduced X]
    [IsIntegral Z] [GlobalTheory.IsNormalScheme Z] (O : Z.Opens) (hO : (O : Set Z).Nonempty)
    (dO : Dense ((f ⁻¹ᵁ O : X.Opens) : Set X))
    (mono : ∀ (W : Scheme.{0}) (a a' : W ⟶ X), (∀ w, f (a w) ∈ O) → a ≫ f = a' ≫ f → a = a')
    (surj : ∀ z ∈ O, ∃ x, f x = z) : IsIso f := by
  have := isIso_restrict f O mono surj
  have hne : Nonempty O := hO.to_subtype
  have hne' : Nonempty O.toScheme := hO.to_subtype
  have : IsIntegral O.toScheme := isIntegral_of_isOpenImmersion O.ι
  have h1 : IsIrreducible (Set.range (inv (f ∣_ O) ≫ (f ⁻¹ᵁ O).ι)) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (Scheme.Hom.continuous _).continuousOn
  have h2 : Set.range (inv (f ∣_ O) ≫ (f ⁻¹ᵁ O).ι) = ((f ⁻¹ᵁ O : X.Opens) : Set X) := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, (inv (f ∣_ O)).surjective.range_comp, Scheme.Opens.range_ι]
  have : IrreducibleSpace X := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← dO.closure_eq, ← h2]
    exact h1.closure
  have : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  exact GlobalTheory.isIso_of_isProper_of_quasiFinite_of_birational f GlobalTheory.IsNormalScheme.isIntegrallyClosed_stalk O hne
end DifferentiableLines.FlagIso
