-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DomGLVal.upper_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:06:52.57214+00:00
-- url     : https://prove2.me/submissions/546cbf30-22af-471a-a472-255441f695d7

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued
import Theorems.hex_49.hex_84.Thm_GlobalTheory_CompanionTheory_DomGLVal_mem_IwGL_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DomGLVal
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
variable (D : CassData (GL (Fin n) L))
namespace GlobalTheory.CompanionTheory.DomGLVal
theorem _root_.solution (hJ : D.J = IwGL L n) (hN : ∀ g, g ∈ D.N ↔ IsUniM g) {x : GL (Fin n) L}
    (hx : x ∈ D.J ⊓ D.N) : IsUniM x ∧ IsUniM x⁻¹ ∧ Integ x ∧ Integ x⁻¹ := by
  have h := (mem_IwGL_iff x).1 (hJ ▸ hx.1)
  exact ⟨(hN _).1 hx.2, (hN _).1 (inv_mem hx.2), h.1, h.2⟩
end GlobalTheory.CompanionTheory.DomGLVal
