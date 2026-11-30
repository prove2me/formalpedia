-- Prove2me | solution 1 for BN.isCompletelyPositive_M_Xconfig_of_p_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:45:39.764668+00:00
-- url     : https://prove2.me/submissions/7b382d64-0008-4396-af7e-8acec116bd41

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Theorems.hex_fe.hex_e6.Thm_P2M_BN_isCompletelyPositive_M_Xconfig_of_config__eq_zero_619deeaa3fd2
import Theorems.hex_2b.hex_5b.Thm_P2M_BN_config__eq_zero_of_p_eq_zero_bfaf21135daf

set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution [NeZero k]
    (s t : Fin k → ℝ) (ρ x : Fin 0 → ℝ) (hs : ∀ i, 0 < s i)
    (ht : ∀ i, 0 < t i) (hmono : Monotone t) :
    IsCompletelyPositive (M (Xconfig s t ρ x)) :=
  isCompletelyPositive_M_Xconfig_of_configγ_eq_zero s t ρ x hs ht hmono
    (fun j => j.elim0) (fun j => j.elim0)
    (configγ_eq_zero_of_p_eq_zero s t ρ x)
end BN
