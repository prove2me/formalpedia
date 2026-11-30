-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.gaussianPartialTerm_summable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:34:44.494269+00:00
-- url     : https://prove2.me/submissions/f831504a-2d0e-4b8e-a269-d071188ec39a

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_16.hex_5a.Thm_Auto_aux_inductPositiveTerms_gaussianPartialTerm_eq_outer

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_inductPositiveTerms
namespace Auto.aux_inductPositiveTerms
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (c : ℝ) (j : ℤ) (x : RealVector γ.k × RealVector γ.k) :
    Summable (fun N : ℕ => gaussianPartialTerm γ i ι w c N j x) := by
  let H : (Fin 2 → ℕ) → ℝ := fun m =>
    c * Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) *
      outerGaussianProduct γ i j x *
      (aux_gaussianDominationWeight m *
        ∑ b ∈ w.B,
          aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j
            (x.1 i, x.2 i))
  have hH : Summable H := by
    dsimp [H]
    exact (w.series_summable j (x.1 i, x.2 i)).mul_left _
  have he : Summable (fun N : ℕ => H (finTwoNatEnum N)) := by
    exact finTwoNatEnum.summable_iff.mpr hH
  refine he.congr ?_
  intro N
  exact (gaussianPartialTerm_eq_outer γ i ι w c N j x).symm
end Auto.aux_inductPositiveTerms
