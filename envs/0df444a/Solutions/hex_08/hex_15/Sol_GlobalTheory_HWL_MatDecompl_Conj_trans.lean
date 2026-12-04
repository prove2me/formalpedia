-- Prove2me | solution 1 for GlobalTheory.HWL.MatDecompl.Conj.trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:11:28.720932+00:00
-- url     : https://prove2.me/submissions/a5814973-d50b-4846-90f9-67a4491450d3

import Mathlib
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Definitions.hex_ee.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesOfPrecomplete
import Theorems.hex_46.hex_15.Thm_GlobalTheory_HWL_MatDecompl_NearM_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_d4.hex_f6.Thm_GlobalTheory_Decompl_Near_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Decompl GlobalTheory.FrobDescent
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.MatDecompl
variable {E A R : Type} [CommRing E] [CommRing A] [CommRing R] {n : Type} [Fintype n]
  [DecidableEq n] {ι : A →+* R} {p : ℕ} {t : R}
namespace GlobalTheory.HWL.MatDecompl
namespace Conj
theorem _root_.solution {φ : R →+* R} {S : Subring R} {F F' F'' : Matrix n n R}
    (h : Conj φ S F F') (h' : Conj φ S F' F'') : Conj φ S F F'' := by
  obtain ⟨V, h1, h2, h3⟩ := h
  obtain ⟨V', h1', h2', h3'⟩ := h'
  exact ⟨V * V', mul_mem h1 h1', h2.mul h2', by
    rw [map_mul, ← mul_assoc, h3, mul_assoc, h3', mul_assoc]⟩
end Conj
end GlobalTheory.HWL.MatDecompl
