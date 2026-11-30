-- Prove2me | solution 1 for GroundTheory.PAdicHodge.DMTeich.ord_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:22:16.60948+00:00
-- url     : https://prove2.me/submissions/45556251-e0f5-4ebc-82ab-8ceb7f8499f5

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Theorems.hex_24.hex_e1.Thm_P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif_frob___633d2ba0b5db
import Theorems.hex_50.hex_4b.Thm_GroundTheory_PAdicHodge_DMTeich_ord_spec
import Theorems.hex_bd.hex_00.Thm_GroundTheory_PAdicHodge_DMTeich_ord_eq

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
namespace GroundTheory.PAdicHodge.DMTeich
theorem _root_.solution {a : T.B} (ha : a ≠ 0) : ord U (F.toB a) = ord U a := by
  obtain ⟨u, hu⟩ := ord_spec (U := U) ha
  refine ord_eq (u := Units.map (F.φ : Γ →+* Γ).toMonoidHom u) ?_
  conv_lhs => rw [hu]
  rw [map_mul, map_zpow₀, U.frob_ϖ, TeichFrob.toB_algebraMap]
  rfl
end GroundTheory.PAdicHodge.DMTeich
