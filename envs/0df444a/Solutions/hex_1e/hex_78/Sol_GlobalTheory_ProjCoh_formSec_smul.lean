-- Prove2me | solution 1 for GlobalTheory.ProjCoh.formSec_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:32:54.776006+00:00
-- url     : https://prove2.me/submissions/bf057f55-b225-489b-a21e-dcbcb72aff88

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_42.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqSecHomSecToPow
import Definitions.hex_37.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_NonemptyBasisPolyGrading
import Definitions.hex_7b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsIsoGrCechMapPolyToGamma
import Theorems.hex_06.hex_7e.Thm_GlobalTheory_Twist_zglobal_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter DirectSum
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self)
open GlobalTheory
open GlobalTheory.ProjCoh
open MvPolynomial Twist
variable {X : Scheme.{0}} {L : LB X} {ι : Type} (R : Type) [CommRing R] [Algebra R Γ(X, ⊤)]
  (x : ι → LB.Sec L) (hL : L.IsLB) {n m : ℤ}
namespace GlobalTheory.ProjCoh
theorem _root_.solution (r : R) {p : MvPolynomial ι R} (hp : p ∈ polyGrading ι R n)
    (h : r • p ∈ polyGrading ι R n) :
    Twist.formSec x h = algebraMap R Γ(X, ⊤) r • Twist.formSec x hp :=
  zglobal_ext fun i => by
    rw [zfun_smul, zfun_formSec, zfun_formSec, smul_eq_C_mul, map_mul, chartEval_C]
end GlobalTheory.ProjCoh
