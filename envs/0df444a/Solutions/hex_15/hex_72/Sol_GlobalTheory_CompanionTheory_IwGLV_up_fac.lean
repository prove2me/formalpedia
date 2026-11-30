-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwGLV.up_fac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:14:17.864173+00:00
-- url     : https://prove2.me/submissions/4e895cf9-b873-47f8-bf91-16333be308bd

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_d5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdInvOfBlockTriangular
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Theorems.hex_61.hex_24.Thm_GlobalTheory_CompanionTheory_IwGLV_mem_upSub
import Theorems.hex_33.hex_74.Thm_GlobalTheory_CompanionTheory_IwGLV_iO_apply
import Theorems.hex_52.hex_6c.Thm_GlobalTheory_CompanionTheory_IwGLV_iO_mem
import Theorems.hex_09.hex_59.Thm_GlobalTheory_IwahoriFactor_LowerUnip_shape
import Theorems.hex_34.hex_11.Thm_GlobalTheory_IwahoriFactor_UpperUnip_shape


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
theorem _root_.solution {u : Matrix (Fin n) (Fin n) (OL L)} (hu : UpperUnip 1 u) :
    ∃ U : GL (Fin n) (OL L), (U : Matrix (Fin n) (Fin n) (OL L)) = u ∧
      iO L n U ∈ IwGL L n ⊓ upSub := by
  obtain ⟨U, rfl⟩ : ∃ U : GL (Fin n) (OL L), (U : Matrix (Fin n) (Fin n) (OL L)) = u :=
    ⟨Matrix.nonsingInvUnit u (by rw [hu.det]; exact isUnit_one), rfl⟩
  refine ⟨U, rfl, iO_mem hϖ (hu.shape _), mem_upSub.2 ⟨fun i j hji => ?_, fun i => ?_⟩⟩
  · rw [iO_apply, (hu i j).1 hji]; rfl
  · rw [iO_apply, (hu i i).2.1 rfl]; rfl
end GlobalTheory.CompanionTheory.IwGLV
