-- Prove2me | solution 1 for SYK.GaussianChaos.mvPolynomialLp_dense
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:12:15.625274+00:00
-- url     : https://prove2.me/submissions/d667a99e-7d93-4e80-b07e-7703734b4543

module
public import Definitions.hex_ef.hex_34.Def_SYK_Probability_GaussianChaos_HermiteDensity
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_b3.hex_2f.Def_SYK_Probability_GaussianMomentDetermination
public import Definitions.hex_1e.hex_cf.Def_SYK_Probability_GaussianChaos_PolynomialDensity
public import Theorems.hex_20.hex_c6.Thm_SYK_GaussianChaos_gaussianLpPi_eq_zero_of_dual_moments_zero
section
public section
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
open SYK.Probability
namespace SYK.GaussianChaos
private theorem dualMvPolynomial_aeval {ι : Type*} [Fintype ι]
    (L : StrongDual ℝ (ι → ℝ)) (g : ι → ℝ) :
    MvPolynomial.aeval g (dualMvPolynomial L) = L g := by
  classical
  have hsum : (∑ i, Pi.single i (g i)) = g := Finset.univ_sum_single g
  have hcoeff : ∀ i, L (Pi.single i (g i)) = L (Pi.single i 1) * g i := by
    intro i
    have h : Pi.single i (g i) = (g i) • Pi.single i (1 : ℝ) := by
      ext j
      by_cases hij : i = j <;> simp [hij]
    rw [h, map_smul]
    simp [smul_eq_mul, mul_comm]
  calc
    MvPolynomial.aeval g (dualMvPolynomial L) =
        ∑ i, L (Pi.single i (1 : ℝ)) * g i := by
      simp [dualMvPolynomial]
    _ = ∑ i, L (Pi.single i (g i)) := by
      simp only [hcoeff]
    _ = L g := by
      rw [← map_sum, hsum]
end SYK.GaussianChaos
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
open SYK.Probability
open SYK SYK.GaussianChaos
namespace SYK.GaussianChaos
theorem _root_.solution {ι : Type*} [Fintype ι] :
    (Submodule.span ℝ (Set.range (mvPolynomialLp (ι := ι)))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  apply gaussianLpPi_eq_zero_of_dual_moments_zero f
  intro L n
  let p : MvPolynomial ι ℝ := dualMvPolynomial L ^ n
  have hp : mvPolynomialLp p ∈ Submodule.span ℝ (Set.range (mvPolynomialLp (ι := ι))) :=
    Submodule.subset_span ⟨p, rfl⟩
  have hinner := (Submodule.mem_orthogonal' _ f).mp hf _ hp
  rw [L2.inner_def] at hinner
  have hcoe := (mvPolynomial_eval_memLp_and_hermiteSpan p).choose.coeFn_toLp
  refine (integral_congr_ae ?_).trans hinner
  filter_upwards [hcoe] with g hg
  change f g * (L g) ^ n = (mvPolynomialLp p) g * f g
  have hpoly : MvPolynomial.aeval g p = (L g) ^ n := by
    change MvPolynomial.aeval g (dualMvPolynomial L ^ n) = (L g) ^ n
    rw [map_pow, dualMvPolynomial_aeval]
  rw [mvPolynomialLp, hg, hpoly]
  ring
end SYK.GaussianChaos
