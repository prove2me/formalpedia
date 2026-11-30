-- Prove2me | solution 1 for GlobalTheory.BaseRing.away_RZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:49:11.931451+00:00
-- url     : https://prove2.me/submissions/d0f10f3b-1537-4b65-a7a6-7736d353888a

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
import Theorems.hex_e2.hex_77.Thm_GlobalTheory_BaseRing_away_of_closure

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E)
namespace GlobalTheory.BaseRing
theorem _root_.solution {S S' A : ℕ} (hS' : 0 < S') (hle : RZ H S A ≤ RZ H S' A) :
    letI := (Subring.inclusion hle).toAlgebra
    IsLocalization.Away (S' : RZ H S A) (RZ H S' A) := by
  refine away_of_closure hle (S' : RZ H S A) (by simpa using hS'.ne')
    (by simpa using inv_mem H S' A) _ rfl ?_
  rintro g (rfl | rfl | rfl)
  · exact Or.inl (w_mem H _ _)
  · exact Or.inr (by simp)
  · exact Or.inl (zeta_mem H _ _)
end GlobalTheory.BaseRing
