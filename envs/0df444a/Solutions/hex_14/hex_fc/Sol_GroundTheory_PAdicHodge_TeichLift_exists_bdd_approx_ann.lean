-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_bdd_approx_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:46:52.050075+00:00
-- url     : https://prove2.me/submissions/5d128a3b-20e5-43df-ab53-124ce165eabf

import Mathlib
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Theorems.hex_af.hex_e3.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_add_le
import Theorems.hex_23.hex_a5.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_toAnn
import Theorems.hex_68.hex_0a.Thm_GroundTheory_PAdicHodge_TeichLift_exists_bdd_approx
import Theorems.hex_b4.hex_6f.Thm_GroundTheory_PAdicHodge_TeichLift_exists_coeAnn_near
import Theorems.hex_6f.hex_32.Thm_GroundTheory_PAdicHodge_TeichLift_toAnn_coe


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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable (hr : T.ptRad ξ ∈ Set.Icc (σ0 : ℝ) ρ0)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (x : T.Ann ρ0 σ0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (U : Γ) (hU : T.IsBddElt U), ∀ r : AnnRad ρ0 σ0,
      T.annNorm ρ0 σ0 r (x - T.coeAnn ⟨T.bddB U N, T.bddB_mem_Econ hU N ρ0⟩) < ε := by
  obtain ⟨b, hb⟩ := T.exists_coeAnn_near x (half_pos hε)
  obtain ⟨N, U, hU, hUb⟩ := T.exists_bdd_approx (b : T.RobbaExt ρ0) σ0 (half_pos hε)
  refine ⟨N, U, hU, fun r => ?_⟩
  have h2 : T.annNorm ρ0 σ0 r (T.coeAnn b - T.coeAnn ⟨T.bddB U N, T.bddB_mem_Econ hU N ρ0⟩) < ε / 2 := by
    rw [← toAnn_coe, ← toAnn_coe, ← map_sub, annNorm_toAnn]
    exact hUb (annIoc r) r.2.1
  have e : x - T.coeAnn ⟨T.bddB U N, T.bddB_mem_Econ hU N ρ0⟩ =
      (x - T.coeAnn b) + (T.coeAnn b - T.coeAnn ⟨T.bddB U N, T.bddB_mem_Econ hU N ρ0⟩) := by ring
  rw [e]
  exact (T.annNorm_add_le r _ _).trans_lt (max_lt ((hb r).trans (half_lt_self hε))
    (h2.trans (half_lt_self hε)))
end GroundTheory.PAdicHodge.TeichLift
