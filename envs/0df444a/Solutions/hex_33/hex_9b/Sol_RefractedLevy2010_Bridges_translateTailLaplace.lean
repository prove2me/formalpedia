-- Prove2me | solution 1 for RefractedLevy2010.Bridges.translateTailLaplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:30:23.724556+00:00
-- url     : https://prove2.me/submissions/167ace7a-d7b0-429d-bce5-7cd417505e64

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem solution (W : ℝ → ℝ) (r a b : ℝ)
    (hI : IntegrableOn (fun s => Real.exp (-r*s)*W s) (Ioi (a+b))) :
    IntegrableOn (fun s => Real.exp (-r*s)*W (a+s)) (Ioi b) ∧
      tailLaplace (fun s => W (a+s)) r b =
        Real.exp (r*a)*tailLaplace W r (a+b) := by
  let g (s : ℝ) := Real.exp (-r*s)*W s
  let f (s : ℝ) := a+s
  let A := Real.exp (r*a)
  have hmp : MeasurePreserving f volume volume := measurePreserving_add_left volume a
  have hme : MeasurableEmbedding f := (Homeomorph.addLeft a).measurableEmbedding
  have hS : f ⁻¹' Ioi (a+b) = Ioi b := by
    ext s
    simp [f]
  have hi := (hmp.integrableOn_comp_preimage hme (s := Ioi (a+b))).2 hI
  rw [hS] at hi
  have hE (s : ℝ) : A * g (f s) = Real.exp (-r*s)*W (a+s) := by
    dsimp [A,g,f]
    rw [← mul_assoc,← Real.exp_add]
    ring_nf
  refine ⟨(hi.const_mul A).congr (Eventually.of_forall hE),?_⟩
  have hG := hmp.setIntegral_preimage_emb hme g (Ioi (a+b))
  rw [hS] at hG
  unfold tailLaplace
  simp_rw [← hE]
  rw [integral_const_mul,hG]
