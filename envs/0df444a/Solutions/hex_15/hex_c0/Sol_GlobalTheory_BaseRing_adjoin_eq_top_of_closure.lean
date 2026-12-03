-- Prove2me | solution 1 for GlobalTheory.BaseRing.adjoin_eq_top_of_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:28:53.800236+00:00
-- url     : https://prove2.me/submissions/047a6936-2e2a-4392-9577-0f13d8312a44

import Mathlib
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_7a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientInclusionsEtaleOpenImmersion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.BaseRing
namespace GlobalTheory.BaseRing
theorem _root_.solution {R R' : Subring ℂ} (h : R ≤ R') (x : R') (G : Set ℂ)
    (hG : R' = Subring.closure G) (hx : ∀ g ∈ G, g ∈ R ∨ g = x) :
    letI := (Subring.inclusion h).toAlgebra
    Algebra.adjoin R {x} = ⊤ := by
  letI := (Subring.inclusion h).toAlgebra
  have key : R' ≤ (Algebra.adjoin R {x}).toSubring.map R'.subtype := by
    conv_lhs => rw [hG]
    rw [Subring.closure_le]
    intro g hg
    rcases hx g hg with h1 | h1
    · exact ⟨algebraMap R R' ⟨g, h1⟩, Subalgebra.algebraMap_mem _ _, rfl⟩
    · exact ⟨x, Algebra.subset_adjoin rfl, h1.symm⟩
  rw [eq_top_iff]
  intro y _
  obtain ⟨z, hz, hzy⟩ := key y.2
  have : z = y := Subtype.ext hzy
  exact this ▸ hz
end GlobalTheory.BaseRing
