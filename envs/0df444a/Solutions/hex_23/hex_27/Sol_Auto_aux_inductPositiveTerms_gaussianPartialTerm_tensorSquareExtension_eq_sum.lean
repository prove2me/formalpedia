-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.gaussianPartialTerm_tensorSquareExtension_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:32:07.781692+00:00
-- url     : https://prove2.me/submissions/bcea6218-1bc9-433e-9c9b-21304f5a0aa1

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
    (c : ℝ) (N : ℕ) (j : ℤ) :
    tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
      (gaussianPartialTerm γ i ι w c N j) (sigmaMultiplier γ ι i j) =
    fun y => ∑ b : {b // b ∈ w.B},
      (c * Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) *
        aux_gaussianDominationWeight (finTwoNatEnum N)) *
      tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
        (gaussianBase γ i ι w b.1 (finTwoNatEnum N) j)
        (sigmaMultiplier γ ι i j) y := by
  classical
  funext y
  let a : ℝ := c * Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) *
    aux_gaussianDominationWeight (finTwoNatEnum N)
  let z : RealVector γ.k × RealVector γ.k :=
    (aux_eraseVector (γ.k + 1) (by omega) (Fin.last γ.k) y.1,
      aux_eraseVector (γ.k + 1) (by omega) (Fin.last γ.k) y.2)
  unfold tensorSquareExtension gaussianPartialTerm
  change a * (∑ b ∈ w.B, gaussianBase γ i ι w b
      (finTwoNatEnum N) j z) *
      tensorSquare (sigmaMultiplier γ ι i j)
        (y.1 (Fin.last γ.k), y.2 (Fin.last γ.k)) = _
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_attach]
  rfl
end Auto.aux_inductPositiveTerms
