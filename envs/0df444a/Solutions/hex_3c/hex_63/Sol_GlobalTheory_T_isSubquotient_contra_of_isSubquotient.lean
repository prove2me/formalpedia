-- Prove2me | solution 1 for GlobalTheory.T.isSubquotient_contra_of_isSubquotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:32:15.824219+00:00
-- url     : https://prove2.me/submissions/ae7464db-7edb-4a11-88f6-3397d9ec3716

import Mathlib
import Definitions.hex_86.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContraIsSubquotient
import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_41.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientPreservesSubquotientAltBis
import Theorems.hex_27.hex_44.Thm_GlobalTheory_CompanionTheory_ContraSq_contra_isSubquotient


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RgGu
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {G V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W], (∀ U ∈ nhds (1 : G), ∃ K : Subgroup G, IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ U) → ∀ (ρ : Representation ℂ G V) (τ : Representation ℂ G W), IsSmooth ρ → IsSubquotient τ ρ → IsSubquotient (contra τ) (contra ρ) := by
  first | exact @GlobalTheory.CompanionTheory.ContraSq.contra_isSubquotient | exact GlobalTheory.CompanionTheory.ContraSq.contra_isSubquotient | (intros; apply GlobalTheory.CompanionTheory.ContraSq.contra_isSubquotient <;> assumption)
end _root_.GlobalTheory.T
