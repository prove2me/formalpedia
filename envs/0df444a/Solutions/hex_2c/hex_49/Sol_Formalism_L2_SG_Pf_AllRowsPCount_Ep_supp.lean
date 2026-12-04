-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsPCount.Ep_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:18:26.181871+00:00
-- url     : https://prove2.me/submissions/a7bd34ad-e18d-4387-a3ee-096fd3f0eb8f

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
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsTr Formalism.L2.SG.Pf.AllRowsWt
  Formalism.L2.SG.Pf.AllRowsEtOne Formalism.L2.SG.Pf.AllRowsKpp Formalism.L2.SG.Pf.AllRowsGA
variable {D : D7} (P : G0g D.nd) (ψ : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), AddChar (ZMod (D.host.g kv.1)) ℂ)
variable (p : (Σ k : Fin 2, D.nd.PlG k) → Prop)
namespace Formalism.L2.SG.Pf.AllRowsPCount
theorem _root_.solution (γ : G0g D.nd) (h : (Ep P ψ p).coeff γ ≠ 0) : γ ∈ Sub p := by
  intro i hi
  rw [Ep, pA_coeff] at h
  have hi' := Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ _)
  rw [if_neg hi] at hi'
  exact one_coeff_ne hi'
end Formalism.L2.SG.Pf.AllRowsPCount
