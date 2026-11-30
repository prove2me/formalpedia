-- Prove2me | Definitions.hex_1e.hex_cf.Def_SYK_Probability_GaussianChaos_PolynomialDensity
-- name    : SYK_Probability_GaussianChaos_PolynomialDensity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:09:08.527032+00:00
-- url     : https://prove2.me/theorems/1ecf86c7-7652-593b-b062-8cf8c717f7bb
-- title:
--   Polynomial Density
-- statement:
--   Definitions and structural lemmas for Polynomial Density, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/PolynomialDensity.lean

module
public import Definitions.hex_ef.hex_34.Def_SYK_Probability_GaussianChaos_HermiteDensity
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_b3.hex_2f.Def_SYK_Probability_GaussianMomentDetermination
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
open SYK.Probability
namespace SYK.GaussianChaos
noncomputable def gaussianPositiveMeasurePi {ι : Type*} [Fintype ι]
    (f : Lp ℝ 2 (gaussianCouplings ι)) : Measure (ι → ℝ) :=
  (gaussianCouplings ι).withDensity fun g => ENNReal.ofReal (f g)
noncomputable def dualMvPolynomial {ι : Type*} [Fintype ι]
    (L : StrongDual ℝ (ι → ℝ)) : MvPolynomial ι ℝ := by
  classical
  exact ∑ i, MvPolynomial.C (L (Pi.single i 1)) * MvPolynomial.X i
end SYK.GaussianChaos


