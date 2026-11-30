-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_dim_pos_ebf7229493d0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:11:08.058667+00:00
-- url     : https://prove2.me/submissions/7c1c9091-1c53-4e8b-b15d-0e9f42df981f

import Definitions.hex_f9.hex_ac.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDn
import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
import Theorems.hex_ea.hex_b9.Thm_Formalism_MainNotions_BridgeLemma_d_Dstar_pos
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
include Y
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {C' Cl Cg cb Cu cT CT C0 : ℝ} (hH : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) (hF : UnitaryVolumeMass.FormAt D u) :
    0 < dimPi (hc := D.hcW) u := by
  obtain ⟨-, hD, hC0⟩ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, hdu, -⟩ := hD
  have hlow := (hdu u).1
  have hG : 0 < (D.mem u).A.GamP ^ (-2 : ℤ) := zpow_pos (lt_trans zero_lt_one (D.mem u).A.one_lt_gammaP) _
  have hpos : 0 < (D.duS u : ℝ) :=
    lt_of_lt_of_le (div_pos (mul_pos hG (d_Dstar_pos (D := D))) (by linarith)) hlow
  have hform := hF Y.F0 Y.flag_e_eq_hyperbolic Y.formsAtZero Y.what₂ Y.isRows
  have hnn : 0 ≤ dimPi (hc := D.hcW) u := by
    unfold dimPi
    exact Finset.prod_nonneg fun τ _ => Nat.cast_nonneg _
  rcases hnn.lt_or_eq with h | h
  · exact h
  · rw [← h, mul_zero] at hform
    rw [← hform] at hpos
    exact absurd hpos (lt_irrefl 0)
end Formalism.MainNotions.BridgeLemma₂
