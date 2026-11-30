-- Prove2me | solution 1 for ProbabilityTheory.iIndepFun.indepFun_sum_simplexNormalize_gamma
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:11:44.231122+00:00
-- url     : https://prove2.me/submissions/536deb34-abb8-4b09-a42e-b2c4308f6a10

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_38.hex_ee.Def_StdSimplexMeasure_Radial
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Definitions.hex_00.hex_15.Def_Dirichlet_Gamma
public import Theorems.hex_ee.hex_64.Thm_ProbabilityTheory_iIndepFun_hasLaw_sum_simplexNormalize_gamma
public import Theorems.hex_9e.hex_89.Thm_ProbabilityTheory_iIndepFun_hasLaw_sum_gamma
public import Theorems.hex_ac.hex_05.Thm_ProbabilityTheory_iIndepFun_hasLaw_dirichlet_of_gamma
public import Theorems.hex_28.hex_86.Thm_ProbabilityTheory_isProbabilityMeasure_dirichletMeasure


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal Classical
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
variable [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ι → Ω → ℝ} {b : ι → ℝ} {r : ℝ}
namespace ProbabilityTheory
namespace iIndepFun
theorem _root_.solution
    (h : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gammaMeasure (b i) r) P)
    (hb : b ∈ mvRealBetaDomain) (hr : 0 < r) :
    IndepFun (fun ω => ∑ i, X i ω) (fun ω i => X i ω / ∑ j, X j ω) P := by
  let : IsProbabilityMeasure (dirichletMeasure b) := isProbabilityMeasure_dirichletMeasure hb
  let : IsProbabilityMeasure P := (h.hasLaw_dirichlet_of_gamma hX hb hr).isProbabilityMeasure
  exact (indepFun_iff_hasLaw_prodMk_prod (h.hasLaw_sum_gamma hX hb hr)
    (h.hasLaw_dirichlet_of_gamma hX hb hr)).mpr
      (h.hasLaw_sum_simplexNormalize_gamma hX hb hr)
end iIndepFun
end ProbabilityTheory
