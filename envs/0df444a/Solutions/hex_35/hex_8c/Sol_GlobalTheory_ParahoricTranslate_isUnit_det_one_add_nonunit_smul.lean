-- Prove2me | solution 1 for GlobalTheory.ParahoricTranslate.isUnit_det_one_add_nonunit_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:09:43.472339+00:00
-- url     : https://prove2.me/submissions/bd038cb2-1882-4322-b13d-46c34981f9af

import Mathlib
import Definitions.hex_47.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameTranslateLatticeCosetSubset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.ParahoricTranslate
namespace GlobalTheory.ParahoricTranslate
theorem _root_.solution {O : Type} [CommRing O] [IsLocalRing O] {r : ℕ} (ϖ : O)
    (hϖ : ¬ IsUnit ϖ) (Z : Matrix (Fin r) (Fin r) O) :
    IsUnit (1 + ϖ • Z).det := by
  rw [← IsLocalRing.notMem_maximalIdeal]
  intro h
  set f := Ideal.Quotient.mk (IsLocalRing.maximalIdeal O)
  have h0 : f (1 + ϖ • Z).det = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
  have hf : f ϖ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hϖ))
  have h1 : f.mapMatrix (1 + ϖ • Z) = 1 := by
    rw [map_add, map_one]
    ext i j
    simp [hf]
  rw [RingHom.map_det, h1, Matrix.det_one] at h0
  exact one_ne_zero h0
end GlobalTheory.ParahoricTranslate
