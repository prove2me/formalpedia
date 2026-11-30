-- Prove2me | solution 1 for GroundTheory.PAdicHodge.DMTeich.ofCoord_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:46:53.111085+00:00
-- url     : https://prove2.me/submissions/1cf685a9-a592-41b5-852b-08d89e7af83e

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
variable {F : T.TeichFrob} (U : FixedUnif F)
open FixedUnif
variable {U}
variable {H : Type*} [AddCommGroup H] [Module T.B H]
namespace GroundTheory.PAdicHodge.DMTeich
theorem _root_.solution {n : ℕ} {b : Fin n → H} (hb : LinearIndependent T.B b)
    {x : Fin n → Γ} (h : ofCoord T b x = 0) : x = 0 := by
  funext i
  have := Fintype.linearIndependent_iff.mp hb (fun i => algebraMap Γ T.B (x i)) h i
  exact T.algebraMap_injective (this.trans (map_zero _).symm)
end GroundTheory.PAdicHodge.DMTeich
