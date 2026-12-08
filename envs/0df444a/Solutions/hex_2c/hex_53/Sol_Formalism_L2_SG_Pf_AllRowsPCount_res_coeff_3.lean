-- Prove2me | solution 3 for Formalism.L2.SG.Pf.AllRowsPCount.res_coeff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:41:16.764418+00:00
-- url     : https://prove2.me/submissions/9b98894a-6029-4114-af2f-55697cb4a376

import Mathlib
import Definitions.hex_ce.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsLab
import Definitions.hex_c9.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsPCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
variable {G : Type} [Group G] [Fintype G] [DecidableEq G] (H : Subgroup G) [Fintype H]
theorem solution (A : MonoidAlgebra ℂ G) (h : H) : (res H A).coeff h = A.coeff (h : G) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
