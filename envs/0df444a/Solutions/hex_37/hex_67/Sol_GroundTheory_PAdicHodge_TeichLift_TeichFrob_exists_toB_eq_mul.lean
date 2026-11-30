-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_toB_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:22:24.287303+00:00
-- url     : https://prove2.me/submissions/1e374458-8e16-4d8d-9561-e40270bf4b83

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Theorems.hex_30.hex_57.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists___eq_mul_of_mem_Gcon_34a10f2666bd
import Theorems.hex_76.hex_8a.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_exists_eq___pow_mul_577510a97fbc
import Theorems.hex_a0.hex_99.Thm_GroundTheory_PAdicHodge_TeichLift_eq_zero_of_mul_pow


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
open Polynomial Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution [IsAlgClosed L] (ha : 0 < F.a) {b : T.B} (hb : b ∈ T.Edag)
    (hb0 : b ≠ 0) : ∃ y ∈ T.Edag, y ≠ 0 ∧ ∃ m N : ℕ,
      algebraMap Γ T.B T.π ^ m * F.toB y = algebraMap Γ T.B T.π ^ N * b * y := by
  obtain ⟨ρ, hρ⟩ := hb
  obtain ⟨N, x, hx⟩ := IsLocalization.Away.surj T.π b
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact hb0 (T.eq_zero_of_mul_pow hx)
  have hxc : ConvergesAt (T.zcoeff x) ρ := by
    rw [T.coeffB_eq hx, convergesAt_shift_iff ρ.2.1] at hρ; exact hρ
  obtain ⟨m, x', hxx', hx'0, hz⟩ := T.exists_eq_π_pow_mul hx0
  have hx'c : x' ∈ T.Gcon := ⟨ρ, by rw [hz, convergesAt_shift_iff ρ.2.1]; exact hxc⟩
  obtain ⟨y, hyc, hy0, hy⟩ := F.exists_φ_eq_mul_of_mem_Gcon ha hx'c hx'0
  obtain ⟨σ, hσ⟩ := hyc
  refine ⟨algebraMap Γ T.B y, ⟨σ, ?_⟩, ?_, m, N, ?_⟩
  · rw [T.coeffB_algebraMap]; exact hσ
  · intro h
    have : y = 0 := T.algebraMap_injective (by rw [h, map_zero])
    exact hy0 (by rw [this, map_zero])
  · rw [F.toB_algebraMap, hy, mul_comm (algebraMap Γ T.B T.π ^ N) b, hx, ← map_pow, ← map_mul,
      ← map_mul, hxx']
    congr 1; ring
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
