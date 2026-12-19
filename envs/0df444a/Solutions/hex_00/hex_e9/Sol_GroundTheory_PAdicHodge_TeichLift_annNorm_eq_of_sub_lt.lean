-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.annNorm_eq_of_sub_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:07:49.642552+00:00
-- url     : https://prove2.me/submissions/86778da1-228c-4be1-91f0-324a98ef98fc

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
import Theorems.hex_af.hex_e3.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_add_le
import Theorems.hex_8e.hex_0a.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_sub_le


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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {x y : T.Ann ρ0 σ0} {r : AnnRad ρ0 σ0}
    (h : T.annNorm ρ0 σ0 r (x - y) < T.annNorm ρ0 σ0 r x) :
    T.annNorm ρ0 σ0 r y = T.annNorm ρ0 σ0 r x := by
  have h1 := T.annNorm_sub_le r x (x - y)
  rw [sub_sub_cancel] at h1
  have h2 := T.annNorm_add_le r (x - y) y
  rw [sub_add_cancel] at h2
  apply le_antisymm
  · exact h1.trans (max_le le_rfl h.le)
  · rcases le_max_iff.1 h2 with h3 | h3
    · exact absurd h3 (not_le.2 h)
    · exact h3
end GroundTheory.PAdicHodge.TeichLift
