-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.zeroDiscountRightSecantFromVolterraV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T10:49:13.811074+00:00
-- url     : https://prove2.me/submissions/795cdfc4-8530-44d8-ba2f-c37d982ad371

import Theorems.hex_b7.hex_43.Thm_Kyprianou_Ch08_StageB_causalConvolutionRightSlopeAtOriginV1
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set Topology

/-- Transfer the positive-discount right slope to zero discount via the Volterra identity. -/
theorem solution (f g : ℝ → ℝ) (q : ℝ) (L : EReal)
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hmf : MonotoneOn f (Ici 0)) (hmg : MonotoneOn g (Ici 0))
    (hf0 : 0 ≤ f 0) (hg0 : 0 ≤ g 0) (h0 : g 0 = f 0)
    (hvol : ∀ x : ℝ, 0 < x → g x = f x + q * ∫ s in Ioc 0 x, f s * g (x - s))
    (hL : Tendsto (fun x : ℝ => (((g x - g 0) / x : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto (fun x : ℝ => (((f x - f 0) / x : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 (L + ((-q * (f 0 * g 0) : ℝ) : EReal))) := by
  have hc := Kyprianou.Ch08.StageB.causalConvolutionRightSlopeAtOriginV1
    f g hf hg hmf hmg hf0 hg0
  have hc' := (continuous_coe_real_ereal.tendsto _).comp (hc.const_mul (-q))
  have hadd : ContinuousAt (fun p : EReal × EReal => p.1 + p.2)
      (L, ((-q * (f 0 * g 0) : ℝ) : EReal)) :=
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  refine (hadd.tendsto.comp (hL.prodMk_nhds hc')).congr' ?_
  filter_upwards [hpos] with x hx
  change (((g x - g 0) / x : ℝ) : EReal) +
    ((-q * ((∫ s in Ioc 0 x, f s * g (x - s)) / x) : ℝ) : EReal) =
      (((f x - f 0) / x : ℝ) : EReal)
  rw [← EReal.coe_add]
  congr 1
  rw [hvol x hx, h0]
  ring
