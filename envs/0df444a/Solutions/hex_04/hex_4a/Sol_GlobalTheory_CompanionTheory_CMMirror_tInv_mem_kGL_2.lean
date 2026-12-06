-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.CMMirror.tInv_mem_kGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:45:45.936859+00:00
-- url     : https://prove2.me/submissions/dcac2d10-4fef-470d-9b92-bc596aa86aa1

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolic
import Theorems.hex_d6.hex_ed.Thm_GlobalTheory_CompanionTheory_CMMirror_tInv_coe
import Theorems.hex_2b.hex_be.Thm_GlobalTheory_CompanionTheory_CMMirror_tInv_inv_coe
import Theorems.hex_d4.hex_c6.Thm_GlobalTheory_CompanionTheory_CMMirror_transpose_mem_unitary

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
theorem _root_.solution {E R : Type} [Field E] [CommRing R] (A : Ad E R) (κ : GL ι R) (h : κ ∈ A.kGL ι) :
    tInv κ ∈ A.kGL ι := by
  have hi : κ⁻¹ ∈ A.kGL ι := inv_mem h
  refine ⟨fun r c => ⟨?_, ?_⟩, fun w => ?_⟩
  · rw [tInv_coe]; exact (h.1 c r).2
  · rw [tInv_inv_coe]; exact (h.1 c r).1
  · rw [tInv_coe, Matrix.transpose_map]
    exact transpose_mem_unitary (hi.2 w)
end GlobalTheory.CompanionTheory.CMMirror
