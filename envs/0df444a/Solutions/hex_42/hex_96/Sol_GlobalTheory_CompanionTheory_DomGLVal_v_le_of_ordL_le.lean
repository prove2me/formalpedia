-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DomGLVal.v_le_of_ordL_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:40:25.548543+00:00
-- url     : https://prove2.me/submissions/fb16d9a8-e255-4aca-b550-6ecfa116dc16

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued
import Theorems.hex_66.hex_30.Thm_GlobalTheory_CompanionTheory_DomGLVal_ordL_eq
import Theorems.hex_0e.hex_e9.Thm_GlobalTheory_LGrp_ordL_eq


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
theorem _root_.solution {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) (h : ordL a ≤ ordL b) :
    Valued.v b ≤ Valued.v a := by
  have ha' : Valued.v a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have hb' : Valued.v b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  obtain ⟨A, hA⟩ := WithZero.ne_zero_iff_exists.1 ha'
  obtain ⟨B, hB⟩ := WithZero.ne_zero_iff_exists.1 hb'
  rw [ordL_eq hA.symm, ordL_eq hB.symm] at h
  rw [← hA, ← hB, WithZero.coe_le_coe]
  exact Multiplicative.toAdd_le.1 (by omega)
end GlobalTheory.CompanionTheory.DomGLVal
