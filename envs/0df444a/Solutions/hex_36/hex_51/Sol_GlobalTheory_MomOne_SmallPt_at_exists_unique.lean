-- Prove2me | solution 1 for GlobalTheory.MomOne.SmallPt.at_exists_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:43:22.723701+00:00
-- url     : https://prove2.me/submissions/b8dffc63-ad10-4eea-a3e6-4d3419f4be5e

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_17.hex_82.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUnique
import Theorems.hex_74.hex_83.Thm_GlobalTheory_MomOne_SmallPt_ev_zero
import Theorems.hex_80.hex_80.Thm_GlobalTheory_MomOne_SmallPt_norm_ev_sub_eq
import Theorems.hex_24.hex_19.Thm_GlobalTheory_MomOne_SmallPt_exists_ev_eq
import Theorems.hex_24.hex_de.Thm_GlobalTheory_MomOne_SmallPt_sub_mem_of_u_eq
import Theorems.hex_db.hex_74.Thm_GlobalTheory_MomOne_SmallPt_exists_small
import Theorems.hex_e5.hex_69.Thm_GlobalTheory_MomOne_SmallPt_small_add
import Theorems.hex_35.hex_7c.Thm_GlobalTheory_MomOne_TaylorRead_hat_laws
import Theorems.hex_07.hex_95.Thm_GlobalTheory_MomOne_UW_norm_x_lt
import Theorems.hex_a8.hex_4b.Thm_GlobalTheory_MomOne_UW_x_add
import Theorems.hex_3a.hex_67.Thm_GlobalTheory_MomOne_UW_y_add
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
private lemma u_add_lattice {l : ℂ} (hl : l ∈ M.L.lattice) (p : ℂ) : M.u (p + l) = M.u p := by
  unfold Mdl.u
  by_cases hpL : p ∈ M.L.lattice
  · simp [hpL, add_mem hpL hl]
  · have hpl : p + l ∉ M.L.lattice := fun h' => hpL (by simpa using sub_mem h' hl)
    simp only [hpL, hpl, if_false, UW.x_add M hl p, UW.y_add M hl p]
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
theorem _root_.solution : ∀ (q : ℕ) [Fact q.Prime] (M : Mdl q) (ω : ℂ_[q]), M.MChart ω → (∀ ζ : ℂ_[q], ‖ζ - 1‖ < 1 → ∃ p, M.At ω ζ p) ∧ (∀ p, M.Small p → ∃ ζ, M.At ω ζ p) ∧ (∀ ζ ζ' p, M.At ω ζ p → M.At ω ζ' p → ζ = ζ') ∧ (∀ ζ p p', M.At ω ζ p → (M.At ω ζ p' ↔ p - p' ∈ M.L.lattice)) ∧ M.At ω 1 0 := by
  intro q _ M ω hω
  have hch := hω
  unfold Mdl.MChart Mdl.Chart at hch
  obtain ⟨h, hℓ0, hbd, hc1⟩ := hch
  have hu0 : M.u 0 = 0 := by unfold Mdl.u; simp [zero_mem]
  have hg0 : constantCoeff (hat M.ι (C ω * logS) M.u) = 0 := by
    rw [(TaylorRead.hat_laws q M.ι _ hℓ0).2.2.2.1 M.u, hu0, map_zero]
  have hev0 : ev (hat M.ι (C ω * logS) M.u) 0 = 0 := by rw [ev_zero, hg0]
  have hAt : ∀ ζ p, M.At ω ζ p ↔ M.Small p ∧ ‖ζ - 1‖ < 1 ∧
      ev (hat M.ι (C ω * logS) M.u) (ζ - 1) = M.ι (M.u p) := fun ζ p => Iff.rfl
  have hnorm : ∀ a : ℂ_[q], ‖a‖ < 1 → ‖ev (hat M.ι (C ω * logS) M.u) a‖ = ‖a‖ := fun a ha => by
    have := norm_ev_sub_eq hbd hc1 ha (by simp : ‖(0 : ℂ_[q])‖ < 1)
    rwa [hev0, sub_zero, sub_zero] at this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ζ hζ
    have ht : ‖ev (hat M.ι (C ω * logS) M.u) (ζ - 1)‖ < 1 := by rw [hnorm _ hζ]; exact hζ
    obtain ⟨p, hp, hpu⟩ := exists_small h ht
    exact ⟨p, (hAt _ _).2 ⟨hp, hζ, hpu⟩⟩
  · intro p hp
    obtain ⟨hu1, -, -⟩ := norm_u_w_lt_one_and_w_eq_zero_iff_of_small h hp
    obtain ⟨a, ha, hea⟩ := exists_ev_eq hbd hg0 hc1 hu1
    refine ⟨a + 1, (hAt _ _).2 ⟨hp, by rw [add_sub_cancel_right]; exact ha, ?_⟩⟩
    rw [add_sub_cancel_right]; exact hea
  · intro ζ ζ' p h1 h2
    obtain ⟨-, hζ1, he1⟩ := (hAt _ _).1 h1
    obtain ⟨-, hζ2, he2⟩ := (hAt _ _).1 h2
    have := norm_ev_sub_eq hbd hc1 hζ1 hζ2
    rw [he1, he2, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero, sub_left_inj] at this
    exact this
  · intro ζ p p' h1
    obtain ⟨hp, hζ, he⟩ := (hAt _ _).1 h1
    constructor
    · intro h2
      obtain ⟨hp', -, he'⟩ := (hAt _ _).1 h2
      exact sub_mem_of_u_eq h hp hp' (M.ι.injective (he.symm.trans he'))
    · intro hd
      have hl : p' - p ∈ M.L.lattice := by simpa using neg_mem hd
      have hp' : M.Small p' := by simpa using small_add hl hp
      refine (hAt _ _).2 ⟨hp', hζ, ?_⟩
      rw [he, ← u_add_lattice hl p, add_sub_cancel]
  · refine (hAt _ _).2 ⟨by unfold Mdl.Small; exact Or.inl (zero_mem _), by simp, ?_⟩
    rw [sub_self, hev0, hu0, map_zero]
end GlobalTheory.MomOne.SmallPt
