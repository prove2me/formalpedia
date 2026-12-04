-- Prove2me | solution 1 for GlobalTheory.SymLevelDescent.exists_fg_subalgebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:29:41.357423+00:00
-- url     : https://prove2.me/submissions/b5370825-1486-4e4d-acb0-eb3aedf6e741

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_e3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelObjectDescendsFgSubfield
import Definitions.hex_5f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleTrivialIsoDescendField
import Definitions.hex_1a.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymmetryHypothesisSpreadFromGenericFibre
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPrimitiveRootUnitOnIff
import Theorems.hex_ee.hex_52.Thm_GlobalTheory_ThetaDescent_mem_gen
import Theorems.hex_8f.hex_54.Thm_GlobalTheory_ThetaDescent_subset_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
noncomputable section
open GlobalTheory GlobalTheory.SymLevelDescent
open GlobalTheory.ThetaDescent
namespace GlobalTheory.SymLevelDescent
theorem _root_.solution {o K : Type} [CommRing o] [Field K] (β : o →+* K) (s : Finset K) :
    letI : Algebra o (gen β s) := (β.codRestrict _ (mem_gen β s)).toAlgebra
    ∃ R₀ : Subalgebra o (gen β s), R₀.FG ∧ ∀ x : gen β s, ∃ a ∈ R₀, ∃ b ∈ R₀, x = a / b := by
  letI : Algebra o (gen β s) := (β.codRestrict _ (mem_gen β s)).toAlgebra
  let s₀ : Set (gen β s) := (gen β s).subtype ⁻¹' (s : Set K)
  have hfin : s₀.Finite := s.finite_toSet.preimage (gen β s).subtype.injective.injOn
  refine ⟨Algebra.adjoin o s₀, Subalgebra.fg_def.2 ⟨s₀, hfin, rfl⟩, fun x => ?_⟩
  have hle : Subring.closure (Set.range β ∪ (s : Set K)) ≤
      (Algebra.adjoin o s₀).toSubring.map (gen β s).subtype := by
    refine Subring.closure_le.2 ?_
    rintro y (⟨a, rfl⟩ | hy)
    · exact ⟨algebraMap o _ a, Subalgebra.algebraMap_mem _ a, rfl⟩
    · exact ⟨⟨y, subset_gen β le_rfl hy⟩, Algebra.subset_adjoin hy, rfl⟩
  obtain ⟨a, ha, b, hb, e⟩ := Subfield.mem_closure_iff.1 x.2
  obtain ⟨a, ha', rfl⟩ := hle ha
  obtain ⟨b, hb', rfl⟩ := hle hb
  exact ⟨a, ha', b, hb', Subtype.ext e.symm⟩
end GlobalTheory.SymLevelDescent
