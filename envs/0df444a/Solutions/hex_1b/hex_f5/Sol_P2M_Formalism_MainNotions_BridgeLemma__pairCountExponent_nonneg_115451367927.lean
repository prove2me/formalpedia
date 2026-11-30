-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__pairCountExponent_nonneg_115451367927
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:04:40.717865+00:00
-- url     : https://prove2.me/submissions/71e5a1e7-55e9-471c-abb7-24c95f567b51

import Definitions.hex_f4.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsLab
import Definitions.hex_07.hex_1f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsND
import Theorems.hex_e0.hex_b6.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_f_pos_d5b4e3e348a0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm : ℝ} {q : ℕ}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (D : D7) {c : ℝ} (hc : 0 ≤ c) (s : ℕ) : 0 ≤ pairCountExponent D c s := by
  unfold pairCountExponent cF lg2f
  have : 0 ≤ Real.logb 2 (2 * (D.R.f : ℝ)) := Real.logb_nonneg (by norm_num) (by
    have : (1 : ℝ) ≤ D.R.f := by exact_mod_cast rows_f_pos D
    linarith)
  positivity
end Formalism.MainNotions.BridgeLemma₂
