-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.gaussianBase_eq_outer_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:31:33.622253+00:00
-- url     : https://prove2.me/submissions/f50a1d32-d9c1-45b4-b023-c8a9bdc4a996

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction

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
    (b : ℕ) (m : Fin 2 → ℕ) (j : ℤ)
    (x : RealVector γ.k × RealVector γ.k) :
    gaussianBase γ i ι w b m j x =
      outerGaussianProduct γ i j x *
        aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j (x.1 i, x.2 i) := by
  unfold gaussianBase outerGaussianProduct
  ring
end Auto.aux_inductPositiveTerms
