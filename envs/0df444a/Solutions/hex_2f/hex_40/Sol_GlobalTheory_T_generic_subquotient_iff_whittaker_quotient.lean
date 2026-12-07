-- Prove2me | solution 1 for GlobalTheory.T.generic_subquotient_iff_whittaker_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:09:35.823388+00:00
-- url     : https://prove2.me/submissions/fa096c02-a967-4ac2-bbbd-b7b991d03a19

import Mathlib
import Definitions.hex_1e.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericSubquotientIffWhittakerQuotient
import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_df.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericSubquotientIffWhittakerQuotientStatement
import Theorems.hex_58.hex_17.Thm_GlobalTheory_CompanionTheory_PRep_WhitQuot_isGenericFor_subQuot_iff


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
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle), Continuous ψ → ∀ (N : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin N) k) V), IsSmooth ρ → ∀ A B : Subrepresentation ρ, B ≤ A → (IsGenericFor ψ (subQuot A B) ↔ ¬ A.toSubmodule ≤ B.toSubmodule ⊔ twKer ρ (unipB k (Fin N)) (whitChar ψ N)) := by
  first | exact @GlobalTheory.CompanionTheory.PRep.WhitQuot.isGenericFor_subQuot_iff | exact GlobalTheory.CompanionTheory.PRep.WhitQuot.isGenericFor_subQuot_iff | (intros; apply GlobalTheory.CompanionTheory.PRep.WhitQuot.isGenericFor_subQuot_iff <;> assumption)
end _root_.GlobalTheory.T
