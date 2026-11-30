-- Prove2me | solution 1 for P2M_BN_config__extend_pos_7e22003393ac
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:05:19.567763+00:00
-- url     : https://prove2.me/submissions/2036bf7a-6fae-4844-bdad-b2d73c2e3218

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Theorems.hex_de.hex_e2.Thm_P2M_BN_configExtend__pos_2b16acbaff0d
import Theorems.hex_df.hex_35.Thm_BN_configH_extend_pos
import Theorems.hex_85.hex_b5.Thm_BN_configD_pos
import Theorems.hex_0c.hex_7f.Thm_P2M_BN_config__eq_sum_b7d7c419412f


set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution [NeZero k] (s t : Fin k → ℝ) {ρ : Fin p → ℝ}
    (hρ : ∀ j, 0 < ρ j) (x : Fin p → ℝ) (hs : ∀ i, 0 < s i) {ε : ℝ}
    (hε : 0 < ε) {xstar : ℝ} (hxstar : ∀ i, t i < xstar) :
    0 < configγ s t (configExtendρ ρ ε) (configExtendx x xstar) := by
  have hρε := configExtendρ_pos hρ hε
  rw [configγ_eq_sum s t hρε]
  haveI : Nonempty (Fin k) := ⟨0⟩
  refine sum_pos (fun i _ => ?_) univ_nonempty
  exact div_pos (mul_pos (hs i) (configH_extend_pos t hρ x hε hxstar i))
    (configD_pos t hρε _ i)
end BN
