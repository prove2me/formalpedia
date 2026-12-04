-- Prove2me | solution 1 for GlobalTheory.hdim_twist_of_suppDim_le_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:04:27.180056+00:00
-- url     : https://prove2.me/submissions/740e2356-9c00-4e5f-a809-7feca49b49c1

import Mathlib
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Theorems.hex_0a.hex_f2.Thm_GlobalTheory_hdim_congr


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh
universe u v
open GlobalTheory
variable {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] (k : Type v) [Field k]
  [Algebra k Γ(X, ⊤)] {F : X.Modules} [IsFiniteQC F] (h : suppDim F ≤ 0)
include h
namespace GlobalTheory
theorem _root_.solution {M : LB X} (hM : M.IsLB) (n : ℕ) :
    hdim k (twist F M) n = hdim k F n :=
  (nonempty_twist_iso_of_suppDim_le_zero h hM).elim (hdim_congr k n)
end GlobalTheory
