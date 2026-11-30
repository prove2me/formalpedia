-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwGLV.fact_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:37:53.836694+00:00
-- url     : https://prove2.me/submissions/273497d0-2922-4d76-8a9f-4aaaf8204182

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_d5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdInvOfBlockTriangular
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Theorems.hex_3d.hex_48.Thm_GlobalTheory_CompanionTheory_IwGLV_not_isUnit_piO
import Theorems.hex_ba.hex_25.Thm_GlobalTheory_CompanionTheory_IwGLV_exists_of_mem
import Theorems.hex_15.hex_72.Thm_GlobalTheory_CompanionTheory_IwGLV_up_fac
import Theorems.hex_ea.hex_df.Thm_GlobalTheory_CompanionTheory_IwGLV_low_fac
import Theorems.hex_4c.hex_84.Thm_GlobalTheory_CompanionTheory_IwGLV_diag_fac
import Theorems.hex_ab.hex_48.Thm_GlobalTheory_IwahoriFactor_existsUnique_factor
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr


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
theorem _root_.solution {x : GL (Fin n) L} (hx : x ∈ IwGL L n) :
    ∃ c ∈ IwGL L n ⊓ upSub, ∃ b ∈ IwGL L n ⊓ diagSub, ∃ a ∈ IwGL L n ⊓ lowSub, x = c * b * a := by
  obtain ⟨x', rfl, hs⟩ := exists_of_mem hϖ hx
  obtain ⟨⟨u, d, l⟩, ⟨hu, hl, hf⟩, -⟩ := existsUnique_factor (not_isUnit_piO hϖ) x' hs
  obtain ⟨U, rfl, hU⟩ := up_fac hϖ hu
  obtain ⟨D, hD, hD'⟩ := diag_fac hϖ d
  obtain ⟨W, rfl, hW⟩ := low_fac hϖ hl
  refine ⟨_, hU, _, hD', _, hW, ?_⟩
  rw [← map_mul, ← map_mul]
  congr 1
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hD]
  exact hf
end GlobalTheory.CompanionTheory.IwGLV
