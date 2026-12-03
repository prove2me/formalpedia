-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.SX.term_12_21
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:05:59.753909+00:00
-- url     : https://prove2.me/submissions/a6d162f6-7ac2-486e-955c-8604f076628e

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_79.hex_87.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kap_Pj
import Theorems.hex_e5.hex_7d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_Pj_kap
import Theorems.hex_4a.hex_a5.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_Pj_idem
import Theorems.hex_41.hex_1f.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_zero
import Theorems.hex_8a.hex_15.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_eq
import Theorems.hex_03.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_Pj_idem
import Theorems.hex_32.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kap_Pj
import Theorems.hex_ff.hex_db.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_Pj_kap
import Theorems.hex_a5.hex_91.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_mul
import Theorems.hex_cb.hex_7e.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_SS
import Theorems.hex_17.hex_11.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_SSs
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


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
theorem _root_.solution (Y Y' : ℂ) (ρ : M.Ty P) (m i : ℕ) (hm : m ∈ Icc 1 (P.k - 1)) (hi : i ∈ Icc 1 (P.k - 1)) :
    Pj d.κ ρ * (d.κ (fun ρ => M.xEx P {m} ρ Y) * star (d.SS m) * (d.SS i * d.κ (fun ρ => M.xEx P {i} ρ Y'))) *
      Pj d.κ ρ = if m = i then (M.xEx P {m} ρ Y * M.xEx P {m} ρ Y') • (star (d.SS m) * d.SS m * Pj d.κ ρ)
        else 0 := by
  have e : Pj d.κ ρ * (d.κ (fun ρ => M.xEx P {m} ρ Y) * star (d.SS m) * (d.SS i * d.κ (fun ρ => M.xEx P {i} ρ Y')))
      * Pj d.κ ρ = (Pj d.κ ρ * d.κ (fun ρ => M.xEx P {m} ρ Y)) * (star (d.SS m) * d.SS i) *
        (d.κ (fun ρ => M.xEx P {i} ρ Y') * Pj d.κ ρ) := by simp only [mul_assoc]
  rw [e, Pj_kap, kap_Pj]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  split_ifs with h
  · subst h
    rw [show Pj d.κ ρ * (star (d.SS m) * d.SS m) * Pj d.κ ρ = star (d.SS m) * d.SS m * Pj d.κ ρ by
      rw [hd.nrm m hm, mul_assoc, kap_Pj, mul_smul_comm, Pj_idem], mul_comm (M.xEx P {m} ρ Y')]
  · rw [supp_mul d.κ (supp_SSs hd m) (supp_SS hd i) ρ ρ, smul_zero]
    intro h'
    have := off_eq h' (off_zero.2 rfl) i hi
    simp only [Pi.add_apply, Pi.neg_apply, ee, Pi.zero_apply] at this
    split_ifs at this <;> simp_all
end Formalism.FourierDecayAlt.P.NFx4.SX
