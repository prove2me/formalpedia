-- Prove2me | solution 1 for GlobalTheory.MomOne.SmallPt.sub_mem_of_u_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:38:59.586264+00:00
-- url     : https://prove2.me/submissions/335bf11a-9962-4291-b101-562f52c28651

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_17.hex_82.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUnique
import Theorems.hex_80.hex_80.Thm_GlobalTheory_MomOne_SmallPt_norm_ev_sub_eq
import Theorems.hex_fe.hex_54.Thm_GlobalTheory_MomOne_SmallPt_norm_coeff_one_cub
import Theorems.hex_09.hex_5b.Thm_GlobalTheory_MomOne_SmallPt_bd_cub
import Theorems.hex_93.hex_db.Thm_GlobalTheory_MomOne_SmallPt_ev_cub_small
import Theorems.hex_95.hex_df.Thm_GlobalTheory_MomOne_Mdl_exists_pointHom
import Theorems.hex_07.hex_95.Thm_GlobalTheory_MomOne_UW_norm_x_lt
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk


section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
namespace GlobalTheory.MomOne.SmallPt
variable {q : ℕ} [Fact q.Prime]
variable {M : Mdl q}
private lemma one_lt_norm_y_of_small_of_not_mem (h : M.Ok) {p : ℂ} (hp : M.Small p) (hL : p ∉ M.L.lattice) :
    1 < ‖M.ι (M.y p)‖ := by
  unfold Mdl.Small at hp
  have hx : 1 < ‖M.ι (M.x p)‖ := hp.resolve_left hL
  exact hx.trans (UW.norm_x_lt M h hL hx)
private lemma norm_u_w_lt_one_and_w_eq_zero_iff_of_small (h : M.Ok) {p : ℂ} (hp : M.Small p) :
    ‖M.ι (M.u p)‖ < 1 ∧ ‖M.ι (M.w p)‖ < 1 ∧ (M.w p = 0 ↔ p ∈ M.L.lattice) := by
  by_cases hL : p ∈ M.L.lattice
  · have hu : M.u p = 0 := by unfold Mdl.u; simp [hL]
    have hw : M.w p = 0 := by unfold Mdl.w; simp [hL]
    simp [hu, hw, hL]
  · have hY := one_lt_norm_y_of_small_of_not_mem h hp hL
    have hp2 := hp
    unfold Mdl.Small at hp2
    have hx : 1 < ‖M.ι (M.x p)‖ := hp2.resolve_left hL
    have hxy := UW.norm_x_lt M h hL hx
    have hY0 : 0 < ‖M.ι (M.y p)‖ := zero_lt_one.trans hY
    have hu : M.u p = -M.x p / M.y p := by unfold Mdl.u; simp [hL]
    have hw : M.w p = -1 / M.y p := by unfold Mdl.w; simp [hL]
    have hy0 : M.y p ≠ 0 := fun e => by rw [e, map_zero, norm_zero] at hY; linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hu, map_div₀, map_neg, norm_div, norm_neg, div_lt_one hY0]; exact hxy
    · rw [hw, map_div₀, map_neg, map_one, norm_div, norm_neg, norm_one, div_lt_one hY0]; exact hY
    · rw [hw]; simp [hy0, hL]
end GlobalTheory.MomOne.SmallPt
end
end

set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallPt
variable {q : ℕ} [Fact q.Prime]
variable {M : Mdl q}
namespace GlobalTheory.MomOne.SmallPt
theorem _root_.solution (h : M.Ok) {p p' : ℂ} (hp : M.Small p) (hp' : M.Small p')
    (e : M.u p = M.u p') : p - p' ∈ M.L.lattice := by
  classical
  obtain ⟨-, hw1, hwL1⟩ := norm_u_w_lt_one_and_w_eq_zero_iff_of_small h hp
  obtain ⟨hu2, hw2, hwL2⟩ := norm_u_w_lt_one_and_w_eq_zero_iff_of_small h hp'
  have hU : M.ι (M.u p) = M.ι (M.u p') := by rw [e]
  have hev1 := ev_cub_small h hp
  have hev2 := ev_cub_small h hp'
  rw [hU] at hev1
  have hiso := norm_ev_sub_eq (bd_cub h hu2) (norm_coeff_one_cub h hu2) hw1 hw2
  rw [hev1, hev2, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at hiso
  have hW : M.w p = M.w p' := M.ι.injective hiso
  by_cases hL : p ∈ M.L.lattice
  · have hL' : p' ∈ M.L.lattice := hwL2.1 (by rw [← hW]; exact hwL1.2 hL)
    exact sub_mem hL hL'
  · have hL' : p' ∉ M.L.lattice := fun h' => hL (hwL1.1 (hW.trans (hwL2.2 h')))
    have hy0 : M.y p' ≠ 0 := fun e0 => by
      have := one_lt_norm_y_of_small_of_not_mem h hp' hL'
      rw [e0, map_zero, norm_zero] at this; linarith
    have hy : M.y p = M.y p' := by
      have h0 := hW
      unfold Mdl.w at h0
      simp only [hL, hL', if_false] at h0
      rw [neg_div, neg_div, neg_inj, one_div, one_div, inv_inj] at h0
      exact h0
    have hx : M.x p = M.x p' := by
      have h0 := e
      unfold Mdl.u at h0
      simp only [hL, hL', if_false] at h0
      rw [hy, div_left_inj' hy0, neg_inj] at h0
      exact h0
    obtain ⟨φ, -, hker, hφ⟩ := Mdl.exists_pointHom q M h
    obtain ⟨h1, e1⟩ := hφ p hL
    obtain ⟨h2, e2⟩ := hφ p' hL'
    have hφ0 : φ (p - p') = 0 := by
      rw [map_sub, e1, e2, sub_eq_zero, WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨by rw [hx], by rw [hy]⟩
    exact (hker _).1 hφ0
end GlobalTheory.MomOne.SmallPt
