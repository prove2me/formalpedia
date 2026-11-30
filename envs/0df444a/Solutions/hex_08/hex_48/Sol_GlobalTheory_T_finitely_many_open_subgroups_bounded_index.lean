-- Prove2me | solution 1 for GlobalTheory.T.finitely_many_open_subgroups_bounded_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T18:23:34.866261+00:00
-- url     : https://prove2.me/submissions/fbb11668-28ce-4974-89be-68d8c6ea0fa1

import Mathlib
import Definitions.hex_ba.hex_be.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FinitelyManyOpenSubgroupsBoundedIndex
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_85.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FinitelyManyOpenSubgroupsBoundedIndexStatement
import Theorems.hex_ca.hex_4a.Thm_GlobalTheory_CompanionTheory_GlobalFiniteness_openSubgroups_finite_of_fields_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain CategoryTheory GroundTheory.ProfCoh ReciprocityTheory.Gal Formalism.ConjugateSelfDual
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (S : Set (HeightOneSpectrum (𝓞 F))), (∀ N : ℕ, {E : IntermediateField F Ω | FiniteDimensional F E ∧ IsUnramifiedOutside S E ∧ Module.finrank F E ≤ N}.Finite) → ∀ N : ℕ, {H : Subgroup (galUnramifiedOutside F Ω S) | IsOpen (H : Set (galUnramifiedOutside F Ω S)) ∧ H.index ≠ 0 ∧ H.index ≤ N}.Finite := by
  first | exact @GlobalTheory.CompanionTheory.GlobalFiniteness.openSubgroups_finite_of_fields_finite | exact GlobalTheory.CompanionTheory.GlobalFiniteness.openSubgroups_finite_of_fields_finite | (intros; apply GlobalTheory.CompanionTheory.GlobalFiniteness.openSubgroups_finite_of_fields_finite <;> assumption)
end _root_.GlobalTheory.T
