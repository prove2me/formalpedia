-- Prove2me | solution 1 for LateralTheory.EtaleTrace.H0LimitCoherence.rep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:39:32.46698+00:00
-- url     : https://prove2.me/submissions/8340d01c-dc18-444b-ac4d-a884760e5a0a

import Definitions.hex_ea.hex_91.Def_Development_EtaleCohomology_EtaleTrace_TorsionH0PointAndSections
import Definitions.hex_e3.hex_5f.Def_Development_EtaleCohomology_EtaleTrace_H0LimitCoherence
import Theorems.hex_e9.hex_4c.Thm_LateralTheory_EtaleTrace_H0LimitCoherence_toZModPow_toZl
import Theorems.hex_20.hex_b2.Thm_LateralTheory_EtaleTrace_H0LimitCoherence_coh_of_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.H0LimitCoherence
open LateralTheory.EtaleTrace
variable (l : ℕ) [Fact l.Prime]
variable {l}
namespace LateralTheory.EtaleTrace.H0LimitCoherence
theorem _root_.solution {E : Spc} (ω : Hl l E 0 0)
    (hgen : ∀ j (z : Ht (l ^ j) E 0 0), ∃ a : ℕ, z = a • lv ω j)
    (hord : ∀ j (a : ℕ), a • lv ω j = 0 → l ^ j ∣ a) :
    (∀ x : Hl l E 0 0, ∃ c : ℤ_[l], x = c • ω) ∧ ∀ c : ℤ_[l], c • ω = 0 → c = 0 := by
  have key : ∀ j (s s' : ZMod (l ^ j)), s • lv ω j = s' • lv ω j → s = s' := by
    intro j s s' h
    haveI : NeZero (l ^ j) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
    have h0 : (s - s').val • lv ω j = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod (l ^ j)), ZMod.natCast_zmod_val, sub_smul, h, sub_self]
    obtain ⟨t, ht⟩ := hord j _ h0
    have : (((s - s').val : ℕ) : ZMod (l ^ j)) = 0 := by rw [ht, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [ZMod.natCast_zmod_val] at this
    exact sub_eq_zero.1 this
  have gen : ∀ j (z : Ht (l ^ j) E 0 0), ∃ s : ZMod (l ^ j), z = s • lv ω j := by
    intro j z
    obtain ⟨a, ha⟩ := hgen j z
    exact ⟨a, by rw [Nat.cast_smul_eq_nsmul]; exact ha⟩
  have redω : ∀ j (s : ZMod (l ^ (j + 1))), red (l ^ (j + 1)) (l ^ j) E 0 0 (s • lv ω (j + 1)) =
      (ZMod.castHom (pow_dvd_pow l (Nat.le_succ j)) (ZMod (l ^ j)) s) • lv ω j := by
    intro j s
    haveI : NeZero (l ^ (j + 1)) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
    conv_lhs => rw [← ZMod.natCast_zmod_val s, Nat.cast_smul_eq_nsmul]
    rw [map_nsmul, ZMod.castHom_apply, ZMod.cast_eq_val, Nat.cast_smul_eq_nsmul]
    exact congrArg (s.val • ·) (ω.2 j)
  refine ⟨fun x => ?_, fun c hc => ?_⟩
  · choose s hs using fun j => gen j (lv x j)
    have hc : s ∈ Coh l := coh_of_succ l s fun j => key j _ _ (by
      rw [← redω, ← hs (j + 1), ← hs j]; exact x.2 j)
    refine ⟨toZl l ⟨s, hc⟩, Subtype.ext (funext fun j => ?_)⟩
    haveI : NeZero (l ^ j) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
    change lv x j = (toZl l ⟨s, hc⟩) • (ω.1 j : HtL l j E 0 0)
    rw [HtL.smul_eq l j j le_rfl, toZModPow_toZl]
    change lv x j = (s j).val • lv ω j
    rw [← Nat.cast_smul_eq_nsmul (ZMod (l ^ j)), ZMod.natCast_zmod_val]
    exact hs j
  · refine PadicInt.ext_of_toZModPow.mp fun j => ?_
    haveI : NeZero (l ^ j) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
    rw [map_zero]
    refine key j _ _ ?_
    have h1 : (c • ω).1 j = (0 : Hl l E 0 0).1 j := by rw [hc]
    change c • (ω.1 j : HtL l j E 0 0) = 0 at h1
    rw [HtL.smul_eq l j j le_rfl] at h1
    change (PadicInt.toZModPow j c).val • lv ω j = 0 at h1
    rw [← Nat.cast_smul_eq_nsmul (ZMod (l ^ j)), ZMod.natCast_zmod_val] at h1
    rw [h1, zero_smul]
end LateralTheory.EtaleTrace.H0LimitCoherence
