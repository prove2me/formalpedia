-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsPCount.Gt_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:19:07.088526+00:00
-- url     : https://prove2.me/submissions/42a418f8-dbf4-43ed-befd-4e14920a624e

import Mathlib
import Definitions.hex_ce.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsLab
import Definitions.hex_c9.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsPCount
import Theorems.hex_ae.hex_44.Thm_Formalism_L2_SG_Pf_AllRowsPCount_one_coeff_ne
import Theorems.hex_71.hex_f1.Thm_Formalism_L2_SG_Pf_AllRowsTr_pA_coeff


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
open Classical
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsTr
  Formalism.L2.SG.Pf.AllRowsEtOne Formalism.L2.SG.Pf.AllRowsKpp Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsES
  Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsEtAlg
variable {D : D7}
namespace Formalism.L2.SG.Pf.AllRowsPCount
theorem _root_.solution (k : Fin 2) (t : Tup D k) (γ : G0g D.nd) (h : (pA (Gt k t)).coeff γ ≠ 0) :
    γ ∈ Sub (fun kv : (Σ k' : Fin 2, D.nd.PlG k') => kv.1 = k) := by
  intro i hi
  rw [pA_coeff] at h
  have hi' := Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ _)
  rw [Gt, if_neg hi] at hi'
  exact one_coeff_ne hi'
end Formalism.L2.SG.Pf.AllRowsPCount
