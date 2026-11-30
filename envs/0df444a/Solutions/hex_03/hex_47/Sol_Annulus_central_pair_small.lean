-- Prove2me | solution 1 for Annulus.central_pair_small
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:13.185756+00:00
-- url     : https://prove2.me/submissions/8c402f69-7da7-4cf1-842e-2f91ac7225bc

module
public import Definitions.hex_a8.hex_38.Def_PlanksLean_Overlap_Cone
public import Definitions.hex_60.hex_5e.Def_PlanksLean_Overlap_Needle
public import Definitions.hex_e3.hex_a1.Def_PlanksLean_Overlap_Select
public import Definitions.hex_c7.hex_d0.Def_PlanksLean_Overlap_DenseDisk
public import Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning
public import Theorems.hex_ed.hex_88.Thm_Annulus_band_hole_mass
public import Theorems.hex_88.hex_47.Thm_Annulus_exists_max_partner
public import Theorems.hex_e1.hex_99.Thm_Annulus_Plank_ang_ne_zero_iff
public import Theorems.hex_ac.hex_46.Thm_Annulus_Plank_crossPt_mem_left
public import Theorems.hex_91.hex_ff.Thm_Annulus_Plank_crossPt_mem_right
public import Theorems.hex_08.hex_f3.Thm_Annulus_Plank_norm_crossPt_le
public import Theorems.hex_22.hex_ce.Thm_Annulus_kRho_pos


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) {w : ℝ} (hw0 : 0 < w) (hw : EqualWidth P w)
    (hsep : AngleSep P w) {S : Finset ι} (hfinS : ∀ k ∈ S, ∀ l ∈ S, ¬ IsRemovable P k l)
    (hsmall : volume (holeS P S) < ENNReal.ofReal (kRho ^ 2 / 1000)) :
    ∀ k ∈ S, ∀ l ∈ S, IsCentral (P k) → IsCentral (P l) →
      |inner ℝ (J (P k).n) (P l).n| < 1 / 5 := by
  intro k hk l hl hck hcl
  have hρ := kRho_pos
  by_contra h
  push_neg at h
  have hs0 : 0 < |inner ℝ (J (P k).n) (P l).n| := by linarith
  have hang : (P k).ang (P l) ≠ 0 := (Plank.ang_ne_zero_iff _ _).2 (fun h0 => by
    rw [h0, abs_zero] at h; linarith)
  have hcand : IsCandidate P k l := by
    refine ⟨fun hkl => ?_, hck, ?_, hang, (P k).crossPt (P l), ?_, Plank.crossPt_mem_left _ _,
      Plank.crossPt_mem_right hang⟩
    · subst hkl; rw [inner_J_self, abs_zero] at h; linarith
    · unfold IsDeep; unfold IsCentral at hcl; linarith
    · have h1 := Plank.norm_crossPt_le hang
      unfold IsCentral at hck hcl
      have h2 : (|(P l).mid| + |(P k).mid|) / |inner ℝ (J (P k).n) (P l).n| ≤ 7 / 10 * kRho := by
        rw [div_le_iff₀ hs0]; nlinarith
      linarith
  obtain ⟨l', hl'S, hl'C, hl'max⟩ := exists_max_partner P hl hcand
  obtain ⟨σ, -, -, hmass⟩ := band_hole_mass P hw0 hw hsep hl'C (hfinS k hk l' hl'S) hl'max
  have hge := hl'max l hl hcand
  have h1 := (hmass.trans (measure_mono inter_subset_right)).trans_lt hsmall
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h1
  nlinarith
end Annulus
