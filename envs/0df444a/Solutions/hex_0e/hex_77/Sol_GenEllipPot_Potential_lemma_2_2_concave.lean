-- Prove2me | solution 1 for GenEllipPot.Potential.lemma_2_2_concave
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-02T23:40:52.941375+00:00
-- url     : https://prove2.me/submissions/07b1080c-eac4-42cc-858c-314f47a949e6

import Definitions.hex_e1.hex_36.Def_GenEllipPot_Potential_Model
import Theorems.hex_4c.hex_e3.Thm_ConvexOptimization_log_det_concaveOn
open GenEllipPot.Potential
theorem solution (d : ℕ) (x : ℝ) (hx : 0 < x) :
    ConcaveOn ℝ {S : Matrix (Fin d) (Fin d) ℝ | S.PosSemidef} (fun S => potF S x) := by
  constructor
  · intro S hS T hT a b ha hb _
    exact (Matrix.PosSemidef.smul hS ha).add (Matrix.PosSemidef.smul hT hb)
  · intro S hS T hT a b ha hb hab
    have hp (A : Matrix (Fin d) (Fin d) ℝ) (h : A.PosSemidef) :
        (1 + x • A).PosDef := Matrix.PosDef.one.add_posSemidef (h.smul hx.le)
    have he : a • (1 + x • S) + b • (1 + x • T) =
        1 + x • (a • S + b • T) := by
      simp only [smul_add, smul_comm x a S, smul_comm x b T]
      rw [add_add_add_comm, ← add_smul, hab, one_smul]
    simpa only [potF, he] using
      (ConvexOptimization.log_det_concaveOn.2 (hp S hS) (hp T hT) ha hb hab)
