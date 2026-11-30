-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.Pr_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:22:49.074329+00:00
-- url     : https://prove2.me/submissions/07c9f35f-851d-470a-89da-809dd3fe78f1

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Theorems.hex_8a.hex_3b.Thm_Formalism_MainNotions_AuxBlock8_Pf_basics
import Theorems.hex_97.hex_b6.Thm_Formalism_MainNotions_AuxBlock8_Pf_fill_top
import Theorems.hex_8f.hex_25.Thm_Formalism_MainNotions_AuxBlock8_Pf_mem_TT_of_topsOn
import Theorems.hex_98.hex_a8.Thm_Formalism_MainNotions_AuxBlock8_Pf_kaJ_le
import Theorems.hex_ef.hex_7d.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_sc_b__nonneg_2c11c2965f91


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (P : ParameterChoice' D L) (X : Inst D L) (K : Consts) (hK : K.Nonneg) (b : HH D → ℤ)
    (p : ℕ) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) (t0 : HH D) : 0 ≤ Pr X K b p j t0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hPr1, hPr2⟩ := hK
  obtain ⟨hk, hNm, hSc, hw500, h5, hw1, hw2, hab⟩ := basics P
  have hη := L.etaSz_pos
  have hb' := sc_b'_nonneg L.sc
  have hNm0 : 0 ≤ Nm D := by unfold Nm; exact Nat.cast_nonneg _
  have hcG : 0 ≤ cG L := by unfold cG; linarith
  have hbase : 0 ≤ L.sc.w'' D.R.n + L.etaSz + cG L + Nm D := by linarith
  unfold Pr
  split_ifs with h0
  · apply add_nonneg
    · apply Finset.sum_nonneg
      intro s hs
      have hs' := mem_TT_of_topsOn X p t0 s (Finset.mem_filter.1 hs).1
      have h2 := (X.off_top j (false, s) ⟨rfl, hs'⟩).1
      have h3 := kaJ_le P j hj
      unfold fillG
      rw [fill_top X b j s hs']
      linarith
    · exact mul_nonneg (mul_nonneg hPr1 (Nat.cast_nonneg _)) hbase
  · exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (mul_nonneg (Nat.cast_nonneg _) hbase))
end Formalism.MainNotions.AuxBlock8.Pf
