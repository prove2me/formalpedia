-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocVan.continuous_thC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:06:41.832128+00:00
-- url     : https://prove2.me/submissions/724d3e3d-3285-4b0e-abf1-3f700d2b3390

import Mathlib
import Definitions.hex_6f.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_OnlyIsotropic
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Theorems.hex_28.hex_54.Thm_GlobalTheory_CompanionTheory_LocVan_thC_val
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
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
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.LocVan
theorem _root_.solution : Continuous (thC n) := by
  have hv : ∀ h : Continuous fun g : GL (Fin n) ℂ => (g : Matrix (Fin n) (Fin n) ℂ),
      Continuous fun g : GL (Fin n) ℂ => (g : Matrix (Fin n) (Fin n) ℂ) := id
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have : Continuous fun g : GL (Fin n) ℂ => (g⁻¹ : GL (Fin n) ℂ).valᴴ :=
      (Units.continuous_val.comp continuous_inv).matrix_conjTranspose
    exact this.congr fun g => (thC_val g).symm
  · have : Continuous fun g : GL (Fin n) ℂ => (g : GL (Fin n) ℂ).valᴴ :=
      Units.continuous_val.matrix_conjTranspose
    refine this.congr fun g => ?_
    have : (((thC n g)⁻¹ : GL (Fin n) ℂ)).val = g.valᴴ := by
      rw [← map_inv, thC_val, inv_inv]
    exact this.symm
end GlobalTheory.CompanionTheory.LocVan
