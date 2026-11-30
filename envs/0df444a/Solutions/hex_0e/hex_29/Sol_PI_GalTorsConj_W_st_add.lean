-- Prove2me | solution 1 for PI.GalTorsConj.W.st_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:20:26.447497+00:00
-- url     : https://prove2.me/submissions/c00e5532-7034-4e04-a1e7-abd2dcf294ca

import Mathlib
import Definitions.hex_be.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaloisTorsionConjugacy_WpBridge
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_d1.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaloisTorsionConjugacy_StAddRight
import Theorems.hex_04.hex_c9.Thm_PI_GalTorsConj_W_addX_map
import Theorems.hex_41.hex_45.Thm_PI_GalTorsConj_W_addY_map
import Theorems.hex_16.hex_c4.Thm_PI_GalTorsConj_W_dblX_map
import Theorems.hex_02.hex_f7.Thm_PI_GalTorsConj_W_dblY_map
import Theorems.hex_c6.hex_3c.Thm_PI_GalTorsConj_W_wp_add_mem
import Theorems.hex_a5.hex_63.Thm_PI_GalTorsConj_W_dwp_add_mem
import Theorems.hex_ed.hex_55.Thm_PI_GalTorsConj_W_neg_pair
import Theorems.hex_55.hex_e0.Thm_PI_GalTorsConj_W_pNeg
import Theorems.hex_5a.hex_40.Thm_PI_GalTorsConj_W_rho_inj
import Theorems.hex_69.hex_c2.Thm_PI_GalTorsConj_W_st_add_right
import Theorems.hex_d3.hex_23.Thm_PI_GalTorsConj_W_st_add_left
import Theorems.hex_52.hex_28.Thm_PI_GalTorsConj_W_st_unique
import Theorems.hex_69.hex_2e.Thm_PI_GalTorsConj_W_st_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GalTorsConj PI.GalTorsConj.W
open Formalism.L2.Th1.F
variable {L L' : PeriodPair} {M : IntermediateField ℚ ℂ} {ρ : M →ₐ[ℚ] ℂ}
namespace PI.GalTorsConj.W
theorem _root_.solution (hA : AddLaw) (hD : DblLaw) (hg2 : L.g₂ ∈ M) (hg2' : L'.g₂ = ρ ⟨_, hg2⟩)
    {t t' u u' : ℂ} (ht : St L L' M ρ t t') (hu : St L L' M ρ u u') :
    St L L' M ρ (t + u) (t' + u') := by
  rcases ht with ⟨a1, b1⟩ | ⟨a1, b1, hx1, hy1, e1, f1⟩
  · have := st_add_right (st_add_left hu a1) b1
    rwa [add_comm u t, add_comm u' t'] at this
  have ht : St L L' M ρ t t' := Or.inr ⟨a1, b1, hx1, hy1, e1, f1⟩
  rcases hu with ⟨a2, b2⟩ | ⟨a2, b2, hx2, hy2, e2, f2⟩
  · exact st_add_right (st_add_left ht a2) b2
  have hu : St L L' M ρ u u' := Or.inr ⟨a2, b2, hx2, hy2, e2, f2⟩
  set X1 : M := ⟨_, hx1⟩
  set Y1 : M := ⟨_, hy1⟩
  set X2 : M := ⟨_, hx2⟩
  set Y2 : M := ⟨_, hy2⟩
  by_cases hs : t + u ∈ L.lattice
  · left
    refine ⟨hs, ?_⟩
    obtain ⟨p1, p2⟩ := neg_pair L hs
    have q1 : X2 = X1 := Subtype.ext p1
    have q2 : Y2 = -Y1 := Subtype.ext (by simp [Y1, Y2, p2])
    apply pNeg L' b1 b2
    · rw [e1, e2, q1]
    · rw [f1, f2, q2, map_neg, neg_neg]
  have hs' : t' + u' ∉ L'.lattice := by
    intro h
    obtain ⟨p1, p2⟩ := neg_pair L' h
    rw [e1, e2] at p1
    rw [f1, f2, ← map_neg] at p2
    have k1 := congrArg Subtype.val (rho_inj p1)
    have k2 := congrArg Subtype.val (rho_inj p2)
    have k : L.derivWeierstrassP u = -L.derivWeierstrassP t := k2
    exact hs (pNeg L a1 a2 k1.symm (by linear_combination k))
  right
  refine ⟨hs, hs', ?_⟩
  by_cases hd : t - u ∈ L.lattice
  ·
    have htu : St L L' M ρ t u' := by
      have := st_add_left hu hd
      rwa [show u + (t - u) = t by ring] at this
    have hd' : t' - u' ∈ L'.lattice := st_unique ht htu
    have h2 : 2 * t ∉ L.lattice := by
      intro h
      apply hs
      have := L.lattice.sub_mem h hd
      rwa [show 2 * t - (t - u) = t + u by ring] at this
    have h2' : 2 * t' ∉ L'.lattice := by
      intro h
      apply hs'
      have := L'.lattice.sub_mem h hd'
      rwa [show 2 * t' - (t' - u') = t' + u' by ring] at this
    have et : t + u = 2 * t + -(t - u) := by ring
    have et' : t' + u' = 2 * t' + -(t' - u') := by ring
    have n1 := L.lattice.neg_mem hd
    have n1' := L'.lattice.neg_mem hd'
    obtain ⟨d1, d2⟩ := hD L t a1 h2
    obtain ⟨d1', d2'⟩ := hD L' t' b1 h2'
    set G : M := ⟨_, hg2⟩
    have v1 : L.weierstrassP (t + u) = ((dblX X1 Y1 G : M) : ℂ) := by
      rw [et, wp_add_mem L _ n1, d1]
      exact (dblX_map (algebraMap M ℂ) X1 Y1 G).symm
    have v2 : L.derivWeierstrassP (t + u) = ((dblY X1 Y1 G : M) : ℂ) := by
      rw [et, dwp_add_mem L _ n1, d2]
      exact (dblY_map (algebraMap M ℂ) X1 Y1 G).symm
    refine ⟨by rw [v1]; exact SetLike.coe_mem _, by rw [v2]; exact SetLike.coe_mem _, ?_, ?_⟩
    · rw [et', wp_add_mem L' _ n1', d1', e1, f1, hg2']
      have : (⟨_, (by rw [v1]; exact SetLike.coe_mem _ : L.weierstrassP (t + u) ∈ M)⟩ : M)
          = dblX X1 Y1 G := Subtype.ext v1
      rw [this]
      exact (dblX_map (ρ : M →+* ℂ) X1 Y1 G).symm
    · rw [et', dwp_add_mem L' _ n1', d2', e1, f1, hg2']
      have : (⟨_, (by rw [v2]; exact SetLike.coe_mem _ : L.derivWeierstrassP (t + u) ∈ M)⟩ : M)
          = dblY X1 Y1 G := Subtype.ext v2
      rw [this]
      exact (dblY_map (ρ : M →+* ℂ) X1 Y1 G).symm
  ·
    have hd' : t' - u' ∉ L'.lattice := by
      intro h
      have hut : St L L' M ρ u t' := by
        have := st_add_right hu h
        rwa [show u' + (t' - u') = t' by ring] at this
      exact hd (st_inj ht hut)
    obtain ⟨d1, d2⟩ := hA L t u a1 a2 hd hs
    obtain ⟨d1', d2'⟩ := hA L' t' u' b1 b2 hd' hs'
    have v1 : L.weierstrassP (t + u) = ((addX X1 Y1 X2 Y2 : M) : ℂ) := by
      rw [d1]
      exact (addX_map (algebraMap M ℂ) X1 Y1 X2 Y2).symm
    have v2 : L.derivWeierstrassP (t + u) = ((addY X1 Y1 X2 Y2 : M) : ℂ) := by
      rw [d2]
      exact (addY_map (algebraMap M ℂ) X1 Y1 X2 Y2).symm
    refine ⟨by rw [v1]; exact SetLike.coe_mem _, by rw [v2]; exact SetLike.coe_mem _, ?_, ?_⟩
    · rw [d1', e1, f1, e2, f2]
      have : (⟨_, (by rw [v1]; exact SetLike.coe_mem _ : L.weierstrassP (t + u) ∈ M)⟩ : M)
          = addX X1 Y1 X2 Y2 := Subtype.ext v1
      rw [this]
      exact (addX_map (ρ : M →+* ℂ) X1 Y1 X2 Y2).symm
    · rw [d2', e1, f1, e2, f2]
      have : (⟨_, (by rw [v2]; exact SetLike.coe_mem _ : L.derivWeierstrassP (t + u) ∈ M)⟩ : M)
          = addY X1 Y1 X2 Y2 := Subtype.ext v2
      rw [this]
      exact (addY_map (ρ : M →+* ℂ) X1 Y1 X2 Y2).symm
end PI.GalTorsConj.W
