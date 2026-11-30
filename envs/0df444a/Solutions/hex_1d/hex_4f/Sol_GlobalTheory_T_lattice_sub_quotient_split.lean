-- Prove2me | solution 1 for GlobalTheory.T.lattice_sub_quotient_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:45:55.464847+00:00
-- url     : https://prove2.me/submissions/c2b37078-08dd-4ab5-ac11-ccd1c67f75e7

import Mathlib
import Definitions.hex_a5.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSubQuotientSplit
import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_dc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSubQuotientSplitStatement
import Theorems.hex_36.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_inter_isVBOn_of_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (E : Type) [AddCommGroup E] [Module Ω E] (L : Lat ξ E) (T : Set (Cpt ξ)) (g s : ℕ) (W V : Submodule Ω E) (W' : Submodule Ω (E ⧸ V)), V ≤ W → L.IsVBOn T g W → (L.map V.mkQ).IsVBOn T s W' → (L.inter V).IsVBOn T (Module.finrank Ω V) V ∧ ∀ p ∈ T, ∃ Q : Submodule (regAt ξ p) E, Disjoint Q (L.inter V p) ∧ Q ⊔ L.inter V p = L p := by
  first | exact @GlobalTheory.CompanionTheory.Ar.inter_isVBOn_of_map | exact GlobalTheory.CompanionTheory.Ar.inter_isVBOn_of_map | (intros; apply GlobalTheory.CompanionTheory.Ar.inter_isVBOn_of_map <;> assumption)
end _root_.GlobalTheory.T
