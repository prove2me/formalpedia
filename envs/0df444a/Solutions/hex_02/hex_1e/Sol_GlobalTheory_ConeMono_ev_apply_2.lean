-- Prove2me | solution 2 for GlobalTheory.ConeMono.ev_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:51:21.712585+00:00
-- url     : https://prove2.me/submissions/26dc3d04-7a89-49e9-b235-b695697305c6

import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TermIdeal
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_b8.hex_97.Thm_GlobalTheory_FamAlg_ev_apply
import Theorems.hex_f5.hex_8d.Thm_GlobalTheory_TorsionMatrix_ev_apply
import Theorems.hex_b8.hex_5f.Thm_GlobalTheory_ZM_FormsFamily_ev_apply
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan
open GlobalTheory GlobalTheory.ConeMono
variable {X : Type} [AddCommGroup X]
theorem solution (a b : X) (β : LinearMap.BilinForm ℤ X) : ev a b β = β a b := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
