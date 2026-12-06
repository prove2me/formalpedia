-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.CMMirror.cont_tInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:46:28.676181+00:00
-- url     : https://prove2.me/submissions/abd48af9-be2c-4cdd-897c-a64051d26607

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolic
import Theorems.hex_2b.hex_be.Thm_GlobalTheory_CompanionTheory_CMMirror_tInv_inv_coe
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_24.hex_fa.Thm_GlobalTheory_ThK_Dbl_An_BC_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CMMirror
open Matrix PositivityTheory.RgEis
open scoped NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.CMMirror
theorem _root_.solution {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] : Continuous (tInv (ι := ι) (R := R)) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact (Units.continuous_val.comp continuous_inv).matrix_transpose
  · have : (fun g : GL ι R => ((tInv g)⁻¹ : GL ι R).val) = fun g : GL ι R => (g : Matrix ι ι R)ᵀ := by
      funext g; exact tInv_inv_coe g
    exact this ▸ Units.continuous_val.matrix_transpose
end GlobalTheory.CompanionTheory.CMMirror
