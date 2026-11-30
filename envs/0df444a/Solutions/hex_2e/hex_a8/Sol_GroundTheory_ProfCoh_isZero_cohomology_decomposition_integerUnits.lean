-- Prove2me | solution 1 for GroundTheory.ProfCoh.isZero_cohomology_decomposition_integerUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:07:11.178469+00:00
-- url     : https://prove2.me/submissions/acfbbca8-eb13-4f63-81fa-55cfc0c4623d

import Mathlib
import Definitions.hex_f5.hex_08.Def_GroundTheory_GlobalFields_IdeleGroups_LocalHerbrand
import Definitions.hex_cf.hex_8f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_Unramified
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_22.hex_2a.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Unramified
import Theorems.hex_91.hex_0e.Thm_GroundTheory_ProfCoh_isZero_groupCohomology_decomposition_integerUnits
import Theorems.hex_6d.hex_f7.Thm_GroundTheory_GroupCoh_TateAcyclic_of_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits IsDedekindDomain NumberField GroundTheory.Global
open scoped Pointwise
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
  [w.asIdeal.LiesOver v.asIdeal]
include v
namespace GroundTheory.ProfCoh
theorem _root_.solution
    (he : w.asIdeal.ramificationIdx (𝓞 K) = 1) {n : ℕ} (hn : 1 ≤ n) :
    IsZero (cohomology (Rep.ofMulDistribMulAction (MulAction.stabilizer Gal(L/K) w.asIdeal)
      (w.adicCompletionIntegers L)ˣ) n) :=
  (isZero_groupCohomology_decomposition_integerUnits v w he hn).of_iso
    (cohomologyIsoGroupCohomology _ n)
end GroundTheory.ProfCoh
