-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_G7_proof_aa83b6a02f38
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:50:42.527183+00:00
-- url     : https://prove2.me/submissions/2bcdfba4-1b66-40b8-a360-ff987ab53cfa

import Mathlib
import Definitions.hex_04.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSections
import Definitions.hex_77.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLatticeCount
import Definitions.hex_aa.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallBallVolume
import Definitions.hex_4e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_UnipotentCharacter
import Theorems.hex_2b.hex_88.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsBoundedH_mono_e24ad60e265e
import Theorems.hex_37.hex_32.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsSmallH_isBoundedH_one_1c1b66857c8c
import Theorems.hex_6c.hex_09.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_shortLatticeBasis_33534a7449e1
import Theorems.hex_1b.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_log_ncard_ball_le_5dbb6995cd0f
import Theorems.hex_b9.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_log_card_le_of_injective_08df2606f40c
import Theorems.hex_d7.hex_01.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_eventually_error_le_aa449546e842

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics Module
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace G7
theorem _root_.solution (hG1 : SuccessiveMinimaSpan.Statement) (hE : EuclideanSections.Statement) : G7.Statement := by
  intro K _ ι _ Ω _ _ y D A P0 II hD hII har hb hA hc
  obtain ⟨r, φ, hinj, hdisc, hlat, hnorm, ⟨Cr, hr⟩, hdeg⟩ := hE K ι Ω y D A P0 II hD hII har hb hA hc
  obtain ⟨C, hC⟩ := hG1 K ι Ω y D A P0 hD har hb hA
  set c := max C 0 with hcdef
  have hc0 : 0 ≤ c := le_max_right _ _

  have key : ∀ n : ℕ, ∀ [DiscreteTopology (imageLattice (φ n))] [IsZLattice ℝ (imageLattice (φ n))],
      smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLat y A.a) n ≤
        Real.log 6 + r n * Real.log (1 + r n * c) -
          Real.log (ZLattice.covolume (imageLattice (φ n))) := by
    intro n _ _

    have hle : AddSubgroup.closure
        {s | s ∈ chartLat y A.a n ∧ IsBoundedH (mCoordIdeal y) y A n C s} ≤ chartLat y A.a n :=
      (hC n).le
    have hsp : ∀ (t : Ω) (ht : t ∈ AddSubgroup.closure
        {s | s ∈ chartLat y A.a n ∧ IsBoundedH (mCoordIdeal y) y A n C s}),
        φ n ⟨t, hle ht⟩ ∈ Submodule.span ℝ
          (φ n '' {s : chartLat y A.a n | IsBoundedH (mCoordIdeal y) y A n c (s : Ω)}) := by
      intro t ht
      induction ht using AddSubgroup.closure_induction with
      | mem x hx =>
        exact Submodule.subset_span ⟨⟨x, hx.1⟩, hx.2.mono (le_max_left _ _), rfl⟩
      | zero =>
        have : (⟨0, hle (zero_mem _)⟩ : chartLat y A.a n) = 0 := rfl
        rw [this, map_zero]
        exact zero_mem _
      | add x z hx hz ihx ihz =>
        have : (⟨x + z, hle (add_mem hx hz)⟩ : chartLat y A.a n) = ⟨x, hle hx⟩ + ⟨z, hle hz⟩ := rfl
        rw [this, map_add]
        exact add_mem ihx ihz
      | neg x hx ihx =>
        have : (⟨-x, hle (neg_mem hx)⟩ : chartLat y A.a n) = -⟨x, hle hx⟩ := rfl
        rw [this, map_neg]
        exact neg_mem ihx
    obtain ⟨B⟩ := exists_shortLatticeBasis (imageLattice (φ n))
      (φ n '' {s : chartLat y A.a n | IsBoundedH (mCoordIdeal y) y A n c (s : Ω)})
      (by rintro _ ⟨s, -, rfl⟩; exact ⟨s, rfl⟩)
      (by
        rintro _ ⟨s, rfl⟩
        have hs : (s : Ω) ∈ AddSubgroup.closure
            {s | s ∈ chartLat y A.a n ∧ IsBoundedH (mCoordIdeal y) y A n C s} := by
          rw [hC n]; exact s.2
        exact hsp s hs)
      (by rintro _ ⟨s, hs, rfl⟩; exact hnorm n c s hc0 hs)
    obtain ⟨hfin, hlog⟩ := log_ncard_ball_le (imageLattice (φ n)) hc0 B
    refine le_trans ?_ hlog
    exact log_card_le_of_injective (imageLattice (φ n))
      (fun a : {s : chartLat y A.a n // IsSmallH (mCoordIdeal y) y A n (s : Ω)} => φ n a.1)
      (fun a b h => Subtype.val_injective (hinj n h))
      (fun a => ⟨⟨a.1, rfl⟩, hnorm n 1 a.1 zero_le_one (IsSmallH.isBoundedH_one a.2)⟩) hfin

  have hu0 : ∀ n : ℕ, 0 ≤ smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLat y A.a) n /
      ((n : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) := by
    intro n
    apply div_nonneg _ (by positivity)
    exact Real.log_natCast_nonneg _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine Filter.limsup_le_of_le (isCoboundedUnder_le_of_le atTop hu0) ?_
  filter_upwards [hdeg (ε / 2) (half_pos hε), eventually_error_le D Cr c hc0 r hr (half_pos hε),
    eventually_ge_atTop 1] with n h1 h2 hn
  have := hdisc n
  have : IsZLattice ℝ (imageLattice (φ n)) := hlat n
  have h1' : -Real.log (ZLattice.covolume (imageLattice (φ n))) ≤
      (II K ι (mCoordIdeal y) (D + 1) (fun _ => A) + ε / 2) *
        ((n : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) := h1
  have hk := key n
  have hN : 0 < (n : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  rw [div_le_iff₀ hN]
  nlinarith
end G7
end GroundTheory.Heights₂.Heights.HilbertSamuel
