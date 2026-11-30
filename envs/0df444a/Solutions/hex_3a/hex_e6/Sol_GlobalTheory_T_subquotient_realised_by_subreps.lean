-- Prove2me | solution 1 for GlobalTheory.T.subquotient_realised_by_subreps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:06:12.720009+00:00
-- url     : https://prove2.me/submissions/d026789d-67ab-49f4-83f2-c6a9125db1dc

import Mathlib
import Definitions.hex_42.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientRealisedBySubreps
import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_89.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientRealisedBySubrepsStatement
import Theorems.hex_d0.hex_2f.Thm_GlobalTheory_CompanionTheory_SubquotPres_exists_equiv_subQuot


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
theorem _root_.solution : ∀ {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (π : Representation ℂ G W), IsSubquotient π ρ → ∃ A B : Subrepresentation ρ, B ≤ A ∧ Nonempty (π.Equiv (subQuot A B)) := by
  first | exact @GlobalTheory.CompanionTheory.SubquotPres.exists_equiv_subQuot | exact GlobalTheory.CompanionTheory.SubquotPres.exists_equiv_subQuot | (intros; apply GlobalTheory.CompanionTheory.SubquotPres.exists_equiv_subQuot <;> assumption)
end _root_.GlobalTheory.T
