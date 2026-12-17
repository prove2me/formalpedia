-- Prove2me | Definitions.hex_64.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDensitySymmetric
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDensitySymmetric
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:11:00.199895+00:00
-- url     : https://prove2.me/theorems/644c9942-1518-5c88-acb3-3d501a846d9f
-- title:
--   Vandermonde Density Symmetric
-- statement:
--   Definitions and structural lemmas for Vandermonde Density Symmetric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeDensitySymmetric.lean

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeWeightedRootProductSum
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeBoundaryTermSumIdentity
import Definitions.hex_a6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeSecondDerivativeStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.VdmPolar
open MvPolynomial GlobalTheory.FlagFormDeg
abbrev vdmW (r : ℕ) : MvPolynomial (Option (Fin r)) ℝ :=
  ∏ i : Fin r, ∏ i' ∈ Finset.Ioi i, (X (some i') - X (some i))
abbrev pTwo (r : ℕ) : MvPolynomial (Option (Fin r)) ℝ := ∑ i : Fin r, X (some i) ^ 2
section Gen
variable {U : Type} [Fintype U]
end Gen
end GlobalTheory.VdmPolar
namespace GlobalTheory.VdmPolar
end GlobalTheory.VdmPolar
namespace GlobalTheory.VdmPolar
open MvPolynomial GlobalTheory.FlagFormDeg
def qq (r : ℕ) : Option (Fin r) → Option (Fin r) → ℝ
  | some a, some b => (if a = b then (r : ℝ) + 1 else 0) - 1
  | _, _ => 0
def rId (r e : ℕ) (g : Fin (e + 2) → Option (Fin r)) : ℝ :=
  qq r (g 0) (g 1) * ∏ p : Fin e, if g p.succ.succ = none then 1 else 0
end GlobalTheory.VdmPolar
namespace GlobalTheory.VdmPolar
open MvPolynomial GlobalTheory.FlagFormDeg
end GlobalTheory.VdmPolar
namespace GlobalTheory.VdmPolar
open MvPolynomial GlobalTheory.FlagFormDeg
end GlobalTheory.VdmPolar
namespace GlobalTheory.VdmPolar
open MvPolynomial GlobalTheory.FlagFormDeg
end GlobalTheory.VdmPolar
namespace GlobalTheory.VdmPolar
open MvPolynomial GlobalTheory.FlagFormDeg
end GlobalTheory.VdmPolar


