-- Prove2me | solution 1 for SYK.GaussianChaos.gaussianExpDual_memLp_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:11:05.164609+00:00
-- url     : https://prove2.me/submissions/27816a0f-e1c0-4c4e-9260-17c35758e055

module
public import Definitions.hex_ef.hex_34.Def_SYK_Probability_GaussianChaos_HermiteDensity
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_b3.hex_2f.Def_SYK_Probability_GaussianMomentDetermination
public import Definitions.hex_1e.hex_cf.Def_SYK_Probability_GaussianChaos_PolynomialDensity

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
open SYK.Probability
open SYK SYK.GaussianChaos
namespace SYK.GaussianChaos
theorem _root_.solution {ι : Type*} [Fintype ι]
    (L : StrongDual ℝ (ι → ℝ)) (t : ℝ) :
    MemLp (fun g : ι → ℝ => Real.exp (t * L g)) 2 (gaussianCouplings ι) := by
  letI : IsGaussian (gaussianCouplings ι) := by
    change IsGaussian (Measure.pi fun _ : ι => gaussianReal 0 1)
    infer_instance
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  have hmap : Integrable (fun x : ℝ => Real.exp ((2 * t) * x))
      ((gaussianCouplings ι).map L) := by
    rw [IsGaussian.map_eq_gaussianReal L]
    exact integrable_exp_mul_gaussianReal (2 * t)
  have h := (integrable_map_measure (by fun_prop) (by fun_prop)).mp hmap
  convert h using 1
  funext g
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring
end SYK.GaussianChaos
