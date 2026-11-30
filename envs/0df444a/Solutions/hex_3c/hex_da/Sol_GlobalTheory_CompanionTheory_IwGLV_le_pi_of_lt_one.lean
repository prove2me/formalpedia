-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwGLV.le_pi_of_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:42:13.372312+00:00
-- url     : https://prove2.me/submissions/15d05c90-2a42-420c-909d-1b0793b4b5e0

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_d5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdInvOfBlockTriangular
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.IwahoriFactor
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwGLV
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
variable {ϖ : L}
  (hϖ : Valued.v ϖ = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
include hϖ
namespace GlobalTheory.CompanionTheory.IwGLV
theorem _root_.solution {x : L} (hx : Valued.v x < 1) : Valued.v x ≤ Valued.v ϖ := by
  rw [hϖ]
  generalize Valued.v x = a at hx ⊢
  induction a using WithZero.recZeroCoe with
  | zero => exact zero_le'
  | coe a =>
    rw [WithZero.coe_le_coe]
    rw [← WithZero.coe_one, WithZero.coe_lt_coe] at hx
    have h0 : Multiplicative.toAdd a < 0 := hx
    show Multiplicative.toAdd a ≤ -1
    omega
end GlobalTheory.CompanionTheory.IwGLV
