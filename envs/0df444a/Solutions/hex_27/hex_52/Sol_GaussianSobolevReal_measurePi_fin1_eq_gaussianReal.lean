-- Prove2me | solution 1 for GaussianSobolevReal.measurePi_fin1_eq_gaussianReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:50:27.779527+00:00
-- url     : https://prove2.me/submissions/942730a9-1e5d-4811-bcc3-088bf575e88a

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Theorems.hex_94.hex_e2.Thm_GaussianSobolevReal_measurable_funUnique_symm

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
namespace GaussianSobolevReal
theorem _root_.solution :
    Measure.pi (fun _ : Fin 1 ↦ gaussianReal 0 1) =
      Measure.map (Equiv.funUnique (Fin 1) ℝ).symm (gaussianReal 0 1) := by
  -- Use Measure.pi_eq to characterize the product measure
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply measurable_funUnique_symm (MeasurableSet.univ_pi hs)]
  -- The preimage of Set.univ.pi s under funUnique.symm
  have h_preimage : (Equiv.funUnique (Fin 1) ℝ).symm ⁻¹' Set.univ.pi s = s 0 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Equiv.funUnique_symm_apply]
    constructor
    · intro hx
      have h := hx 0 (Set.mem_univ 0)
      simpa [uniqueElim_const] using h
    · intro hx i _
      have hi : i = 0 := Subsingleton.elim i 0
      subst i
      simpa [uniqueElim_const] using hx
  rw [h_preimage]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
end GaussianSobolevReal
