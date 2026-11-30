-- Prove2me | solution 1 for PI.VolSemiDirect.W.PG.Dat.h_e_pU
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T08:50:36.410035+00:00
-- url     : https://prove2.me/submissions/0d24ebe2-3a65-4fba-9817-329c619007c4

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_76.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjGen
import Theorems.hex_cd.hex_ad.Thm_PI_VolSemiDirect_W_PG_Dat_h_add_right
import Theorems.hex_b5.hex_4b.Thm_PI_VolSemiDirect_W_PG_Dat_h_smul_right
import Theorems.hex_2c.hex_c3.Thm_PI_VolSemiDirect_W_PG_Dat_h_sum_right
import Theorems.hex_92.hex_a7.Thm_PI_VolSemiDirect_W_PG_Dat_pX_apply
import Theorems.hex_42.hex_04.Thm_PI_VolSemiDirect_W_PG_Dat_pXv_apply
import Theorems.hex_29.hex_e6.Thm_PI_VolSemiDirect_W_PG_Dat_pz_apply
import Theorems.hex_7b.hex_c5.Thm_PI_VolSemiDirect_W_PG_Dat_pU_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W PI.VolSemiDirect.W.PG
open Formalism.UG
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}
open PI.VolSemiDirect.W.PG.Dat
variable (D : Dat A n r)
variable {D}
variable (D)
variable {D}
namespace PI.VolSemiDirect.W.PG.Dat
theorem _root_.solution (H : D.Hyp) (a : Fin r) (v : n → A) : D.h (D.e a) (D.pU v) = D.h (D.e a) v := by
  simp [pU_apply, pX_apply, pXv_apply, pz_apply, h_add_right, h_sum_right, h_smul_right, H.ee, H.ef, H.ez]
end PI.VolSemiDirect.W.PG.Dat
