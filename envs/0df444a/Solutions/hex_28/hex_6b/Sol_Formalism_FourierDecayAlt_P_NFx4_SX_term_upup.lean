-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.term_upup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:59:27.813421+00:00
-- url     : https://prove2.me/submissions/f9cb8590-fe92-4d2b-a7d7-e018401eebe3

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_79.hex_87.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kap_Pj
import Theorems.hex_5b.hex_57.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_of_up
import Theorems.hex_32.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kap_Pj
import Theorems.hex_cb.hex_7e.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_SS
import Theorems.hex_3a.hex_36.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_left_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution {i m : ℕ} {ρ τ : M.Ty P} (hτ : M.Up P m ρ τ) (σ : M.Ty P) (g h : M.Ty P → ℂ) :
    Pj d.κ σ * (d.SS i * d.κ g * (d.SS m * d.κ h)) * Pj d.κ ρ =
      (h ρ * g τ) • (Pj d.κ σ * (d.SS i * d.SS m) * Pj d.κ ρ) := by
  have hs : d.SS m * Pj d.κ ρ = Pj d.κ τ * d.SS m * Pj d.κ ρ := left_single hd (supp_SS hd m) (off_of_up hτ)
  rw [show Pj d.κ σ * (d.SS i * d.κ g * (d.SS m * d.κ h)) * Pj d.κ ρ =
      Pj d.κ σ * d.SS i * (d.κ g * (d.SS m * (d.κ h * Pj d.κ ρ))) by simp only [mul_assoc], kap_Pj, mul_smul_comm,
    mul_smul_comm, mul_smul_comm, hs, show d.κ g * (Pj d.κ τ * d.SS m * Pj d.κ ρ) = d.κ g * Pj d.κ τ * d.SS m * Pj d.κ ρ by
      simp only [mul_assoc], kap_Pj, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← hs]
  simp only [mul_assoc]
end Formalism.FourierDecayAlt.P.NFx4.SX
