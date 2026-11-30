-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.gaussianPartialTerm_eq_outer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:33:11.590268+00:00
-- url     : https://prove2.me/submissions/53023089-e8bc-401e-91ec-e3252077ce3c

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_54.hex_b4.Thm_Auto_aux_inductPositiveTerms_sumGaussianBase_eq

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
    (c : ℝ) (N : ℕ) (j : ℤ) (x : RealVector γ.k × RealVector γ.k) :
    gaussianPartialTerm γ i ι w c N j x =
      c * Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) *
        outerGaussianProduct γ i j x *
        (aux_gaussianDominationWeight (finTwoNatEnum N) *
          ∑ b ∈ w.B,
            aux_dominatingGaussianTerm (w.scales b (finTwoNatEnum N))
              (w.orientation b) j (x.1 i, x.2 i)) := by
  unfold gaussianPartialTerm
  rw [sumGaussianBase_eq]
  ring
end Auto.aux_inductPositiveTerms
