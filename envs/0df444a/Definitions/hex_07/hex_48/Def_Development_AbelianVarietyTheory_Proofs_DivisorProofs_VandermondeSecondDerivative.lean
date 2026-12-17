-- Prove2me | Definitions.hex_07.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeSecondDerivative
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeSecondDerivative
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:08:38.534488+00:00
-- url     : https://prove2.me/theorems/0748fd87-b9c7-5042-80ae-94ed55526598
-- title:
--   Vandermonde Second Derivative
-- statement:
--   Definitions and structural lemmas for Vandermonde Second Derivative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeSecondDerivative.lean

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeWeightedRootProductSum
import Definitions.hex_c3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeLaplacianVanishesStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory Matrix
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (emb jacDens)
open GlobalTheory.FlagFibre (Low uni)
open GlobalTheory.FlagFormDeg (apolar)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open scoped ContDiff ComplexOrder Classical
noncomputable section
namespace GlobalTheory.VdmApolarPair
open MvPolynomial
section General
variable {ν : Type} [Fintype ν]
end General
end GlobalTheory.VdmApolarPair
namespace GlobalTheory.VdmApolarPair
open MvPolynomial
section Vdm
variable (r : ℕ)
def vdm : MvPolynomial (Option (Fin r)) ℝ :=
  ∏ i : Fin r, ∏ i' ∈ Finset.Ioi i, (X (some i') - X (some i))
def psq : MvPolynomial (Option (Fin r)) ℝ := ∑ i : Fin r, X (some i) ^ 2
def pone : MvPolynomial (Option (Fin r)) ℝ := ∑ i : Fin r, X (some i)
def bb (a c : Fin r) : ℝ := apolar (psq r * vdm r) (X (some a) * (X (some c) * vdm r))
end Vdm
end GlobalTheory.VdmApolarPair
namespace GlobalTheory.VdmApolarPair
open MvPolynomial
section Sums
variable (r : ℕ)
end Sums
end GlobalTheory.VdmApolarPair
namespace GlobalTheory.VdmApolarPair
open MvPolynomial
end GlobalTheory.VdmApolarPair


