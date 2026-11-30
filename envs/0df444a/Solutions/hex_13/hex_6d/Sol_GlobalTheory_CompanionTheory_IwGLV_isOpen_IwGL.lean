-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwGLV.isOpen_IwGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:52:49.269309+00:00
-- url     : https://prove2.me/submissions/407440bd-4e83-495a-bf1a-643cf6d2a72a

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_d5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdInvOfBlockTriangular
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Theorems.hex_a9.hex_26.Thm_GlobalTheory_CompanionTheory_IwGLV_mem_IwGL_iff_isIw
import Theorems.hex_01.hex_13.Thm_GlobalTheory_CompanionTheory_IwGLV_isOpen_isIw_set
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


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
namespace GlobalTheory.CompanionTheory.IwGLV
theorem _root_.solution : IsOpen ((IwGL L n : Subgroup (GL (Fin n) L)) : Set (GL (Fin n) L)) := by
  have : ((IwGL L n : Subgroup (GL (Fin n) L)) : Set (GL (Fin n) L)) =
      {g : GL (Fin n) L | IsIw (g : Matrix (Fin n) (Fin n) L)} ∩
        {g : GL (Fin n) L | IsIw ((g⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)} := by
    ext g; exact mem_IwGL_iff_isIw
  rw [this]
  exact (isOpen_isIw_set _ Units.continuous_val).inter
    (isOpen_isIw_set _ (Units.continuous_val.comp continuous_inv))
end GlobalTheory.CompanionTheory.IwGLV
