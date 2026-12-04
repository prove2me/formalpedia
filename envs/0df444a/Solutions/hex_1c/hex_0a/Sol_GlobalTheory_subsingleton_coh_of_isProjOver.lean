-- Prove2me | solution 1 for GlobalTheory.subsingleton_coh_of_isProjOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:34:37.913313+00:00
-- url     : https://prove2.me/submissions/aaf98057-664d-4655-8cdd-aa19def28caa

import Mathlib
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Theorems.hex_97.hex_0e.Thm_GlobalTheory_IsAmpleLB_subsingleton_coh_of_suppDim_lt
import Theorems.hex_59.hex_fc.Thm_GlobalTheory_isNoetherian_of_isProjOver
import Theorems.hex_b1.hex_ac.Thm_GlobalTheory_exists_isAmpleLB_of_isProjOver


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
variable {X : Scheme.{0}} {L : LB X}
namespace GlobalTheory
theorem _root_.solution {R : Type} [CommRing R] [IsNoetherianRing R] {f : X ⟶ Sp R}
    (hf : IsProjOver f) (F : X.Modules) [IsFiniteQC F] {n : ℕ} (hn : suppDim F < n) :
    Subsingleton (coh F n) :=
  have := isNoetherian_of_isProjOver hf
  have ⟨_, h⟩ := exists_isAmpleLB_of_isProjOver hf
  h.subsingleton_coh_of_suppDim_lt F hn
end GlobalTheory
