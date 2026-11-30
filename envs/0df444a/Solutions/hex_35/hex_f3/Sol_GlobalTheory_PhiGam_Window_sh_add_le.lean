-- Prove2me | solution 1 for GlobalTheory.PhiGam.Window.sh_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:37:33.977962+00:00
-- url     : https://prove2.me/submissions/8fd91cb9-327c-48e5-9ac7-f686c7c83dc8

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Theorems.hex_89.hex_d1.Thm_GlobalTheory_PhiGam_Window_sh_succ_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Window
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]
namespace GlobalTheory.PhiGam.Window
theorem _root_.solution (a : ℤ) (m : ℕ) (N : Submodule k⟦X⟧ V) : sh (a + m) N ≤ sh a N := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine le_trans ?_ ih
    rw [Nat.cast_succ, ← add_assoc]; exact sh_succ_le _ _
end GlobalTheory.PhiGam.Window
