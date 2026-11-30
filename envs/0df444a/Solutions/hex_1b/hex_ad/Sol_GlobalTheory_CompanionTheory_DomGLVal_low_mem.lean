-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DomGLVal.low_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:57:23.390457+00:00
-- url     : https://prove2.me/submissions/a1f109ce-2fc2-41a7-9411-380439e7a7b1

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued
import Theorems.hex_49.hex_84.Thm_GlobalTheory_CompanionTheory_DomGLVal_mem_IwGL_iff
import Theorems.hex_ea.hex_8f.Thm_GlobalTheory_CompanionTheory_DomGLVal_conj_inv
import Theorems.hex_71.hex_27.Thm_GlobalTheory_CompanionTheory_DomGLVal_integ_low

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
namespace GlobalTheory.CompanionTheory.DomGLVal
theorem _root_.solution {s : GL (Fin n) L} {e : Fin n → L} (he : ∀ i, e i ≠ 0)
    (hs : (s : Matrix (Fin n) (Fin n) L) = Matrix.diagonal e) {g : GL (Fin n) L} (hg : IsLowUniM g)
    (hg' : IsLowUniM g⁻¹)
    (h : ∀ i j, j < i → Valued.v (e i * (g : Matrix (Fin n) (Fin n) L) i j * (e j)⁻¹) < 1)
    (h' : ∀ i j, j < i → Valued.v (e i * ((g⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j * (e j)⁻¹) < 1) :
    s * g * s⁻¹ ∈ IwGL L n ∧ IsLowUniM (s * g * s⁻¹) :=
  ⟨(mem_IwGL_iff _).2 ⟨(integ_low he hs hg h).1, by rw [conj_inv]; exact (integ_low he hs hg' h').1⟩,
    (integ_low he hs hg h).2⟩
end GlobalTheory.CompanionTheory.DomGLVal
