-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.segHyp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:23:14.078853+00:00
-- url     : https://prove2.me/submissions/7f90a7f2-4c26-4c6f-addf-6ea383b293e6

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Theorems.hex_47.hex_a6.Thm_Formalism_MainNotions_ColumnSystems_Pf_dist_odd
import Theorems.hex_c3.hex_5e.Thm_Formalism_MainNotions_ColumnSystems_Pf_dist_pos_lt
import Theorems.hex_6e.hex_f1.Thm_Formalism_MainNotions_ColumnSystems_Pf_dist_strictMono
import Theorems.hex_18.hex_8d.Thm_Formalism_MainNotions_ColumnSystems_Pf_next_mem
import Theorems.hex_3c.hex_a6.Thm_Formalism_MainNotions_ColumnSystems_Pf_pos_mem
import Theorems.hex_72.hex_f3.Thm_Formalism_MainNotions_ColumnSystems_Pf_segG_even
import Theorems.hex_4d.hex_ef.Thm_Formalism_MainNotions_ColumnSystems_Pf_sigma_iff
import Theorems.hex_18.hex_6c.Thm_Formalism_MainNotions_ColumnSystems_Pf_start_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {s r : ℕ}
variable {p : ℕ} {S : SegData s} {b' de be aS Q : ℝ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 Cde CE1 CE2 H : ℝ} {X : Loc} (St : Std C0 Cde CE1 CE2 H X) (j : Fin (numSeg X.TT)) :
    SegHyp X.p (X.seg C0 CE1 CE2 j) X.b' (X.de C0 Cde) (_root_.Formalism.MainNotions.ColumnSystems.Pf.be X C0) (X.aT (segStart X.TT j) : ℝ) X.Q where
  p5 := St.p5
  G2 := by
    show 2 ≤ segG X.TT j
    have h1 := segG_even St.nEven X.TT j
    have h2 : 0 < segG X.TT j := by
      unfold segG
      split_ifs with h
      · have := St.n2
        omega
      · omega
    rw [Nat.even_iff] at h1
    omega
  dlt := dist_pos_lt X.TT j
  dodd := dist_odd St.nEven X.TT j
  dmono := dist_strictMono X.TT j
  sig := fun i => sigma_iff X.p (by have := St.p5; omega) X.TT X.bT X.a X.b' X.Y _ _ j i
  bpos := St.bpos
  La0 := by
    show 0 ≤ X.La C0
    linarith [St.La1]
  errorNonneg := St.E0nn
  bT := fun i => St.winB _ (pos_mem X.TT j i).1
  bP := (St.winB _ (next_mem X.TT j).1).2
  be0 := St.be0
  beLe := by
    have h1 := St.beLe
    have h2 := St.La1
    have hk : 0 < X.k := by
      unfold Loc.k
      positivity
    have h3 : 0 ≤ 18 * (X.N1 : ℝ) * X.La C0 / X.k := by positivity
    linarith
  de6 := St.de6
  band := St.band
  aS := (St.winA _ (start_mem X.TT j).1).1
  sp := by
    have h1 : (segS X.TT j : ℝ) ≤ (X.N1 : ℝ) := by exact_mod_cast (St.segB j).2
    have h2 := St.N1k
    have h3 := St.pk
    have h4 := St.Y1
    have h5 : (0 : ℝ) ≤ (X.N1 : ℝ) := Nat.cast_nonneg _
    have hk1 : 1 ≤ X.k := by linarith
    have h6 : X.k ≤ X.k ^ 2 := by nlinarith
    have h7 : X.k ^ 2 * 1 ≤ X.k ^ 2 * X.Y ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith
  Q := by
    show (X.p : ℝ) ^ (segG X.TT j) ≤ (X.p : ℝ) ^ X.G'
    have hp : (1 : ℝ) ≤ (X.p : ℝ) := by
      have := St.p5
      exact_mod_cast (by omega : 1 ≤ X.p)
    exact pow_le_pow_right₀ hp (St.segB j).1
end Formalism.MainNotions.ColumnSystems.Pf
