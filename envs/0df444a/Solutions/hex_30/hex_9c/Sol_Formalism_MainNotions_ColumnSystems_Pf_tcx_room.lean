-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.tcx_room
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:38:49.465285+00:00
-- url     : https://prove2.me/submissions/b6834536-0abb-4e45-aa49-d0ebd4866fed

import Definitions.hex_77.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCNumDef
import Definitions.hex_35.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PolyUpperBoundDelta
import Definitions.hex_00.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCXNum
import Theorems.hex_db.hex_a2.Thm_Formalism_MainNotions_ColumnSystems_Pf_tcx_roomR
import Theorems.hex_ba.hex_ae.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_Q1
import Theorems.hex_9e.hex_26.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_be18
import Theorems.hex_1e.hex_c0.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_eps0
import Theorems.hex_a0.hex_c7.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_eps_ge
import Theorems.hex_06.hex_82.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_forty_epsilon_le_delta
import Theorems.hex_69.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_k5
import Theorems.hex_52.hex_d0.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_levels
import Theorems.hex_82.hex_ac.Thm_Formalism_MainNotions_ColumnSystems_Pf_coarse_bounds
import Theorems.hex_26.hex_9e.Thm_Formalism_MainNotions_ColumnSystems_Pf_segHyp_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (St : Std C0 Cde CE1 CE2 1 X) (hc : 1 ≤ X.c) (j : Fin (numSeg X.TT))
    (b : SegBlock (segS X.TT j) X.m) (hdig : DigitsOK X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) b)
    (i : Fin (segS X.TT j)) :
    (X.c : ℝ) * (ka1 X + 2 * X.Q + 3 * X.k) + 4 ≤
      X.de C0 Cde / 4 * (coarseA X.p (X.seg C0 CE1 CE2 j) b i : ℝ) := by
  have H := segHyp_of St j
  obtain ⟨hP0, -, -, hQ, hPQ⟩ := St.levels j i
  have hcb := coarse_bounds (X.bT (segPos X.TT j i)) (X.p ^ (segG X.TT j - (segDists X.TT j).get i)) (b.rz i)
    (fun c => (hdig.1 i c).1) (hdig.2.1 i).1 (hdig.2.1 i).2
  have hAP : (X.bT (segPos X.TT j i) : ℝ) - X.k * ((X.p ^ (segG X.TT j - (segDists X.TT j).get i) : ℕ) : ℝ) <
      (coarseA X.p (X.seg C0 CE1 CE2 j) b i : ℝ) * ((X.p ^ (segG X.TT j - (segDists X.TT j).get i) : ℕ) : ℝ) := hcb.2
  have hbT : X.b' * (1 - _root_.Formalism.MainNotions.ColumnSystems.Pf.be X C0) ≤ (X.bT (segPos X.TT j i) : ℝ) := (H.bT i).1
  have hc1 : (1 : ℝ) ≤ (X.c : ℝ) := by exact_mod_cast hc
  exact tcx_roomR St.bpos hAP hbT St.be18 St.eps0 St.de6 St.forty_epsilon_le_delta St.eps_ge St.k5 St.Q1 hP0 (hPQ.trans hQ) St.N1k
    St.N2 St.Y1 St.Hc hc1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) rfl
end Formalism.MainNotions.ColumnSystems.Pf
