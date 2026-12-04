-- Prove2me | solution 1 for Formalism.IndefR.Fock.DeltaPf.deltaAt_fock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:56:49.175752+00:00
-- url     : https://prove2.me/submissions/f324ff41-e214-41da-8ccf-db7093e6d5fb

import Definitions.hex_57.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_SquareNormIntegralNonneg
import Definitions.hex_f7.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HookBound
import Definitions.hex_2d.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_DeltaPf
import Theorems.hex_f5.hex_bf.Thm_Formalism_IndefR_Fock_DeltaPf_fockF_mul_of_disjoint
import Theorems.hex_b5.hex_44.Thm_Formalism_IndefR_Fock_DeltaPf_fockF_pm
import Theorems.hex_da.hex_03.Thm_Formalism_IndefR_Fock_DeltaPf_PmEq_mem
import Theorems.hex_5c.hex_34.Thm_Formalism_IndefR_Fock_DeltaPf_plusPart_eq
import Theorems.hex_6c.hex_c4.Thm_Formalism_IndefR_Fock_DeltaPf_minusPart_pm
import Theorems.hex_d1.hex_b5.Thm_Formalism_IndefR_Fock_DeltaPf_fockF_psiP
import Theorems.hex_28.hex_74.Thm_Formalism_IndefR_Fock_DeltaPf_fockF_psiM
import Theorems.hex_17.hex_8d.Thm_Formalism_IndefR_Fock_DeltaPf_psiP_mem_supported
import Theorems.hex_26.hex_fb.Thm_Formalism_IndefR_Fock_DeltaPf_psiM_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DeltaPf
open Formalism.REAL
variable {D : D7} {m n : ℕ}
namespace Formalism.IndefR.Fock.DeltaPf
theorem _root_.solution (τ : D.what₂.Tau) (P Q : ℕ) (hm : P + Q ≤ m) (hPn : P ≤ n) (hQn : Q ≤ n) (ap am : ℕ → ℕ) :
    fockF (deltaAt (D := D) (m := m) (n := n) τ P ap Q am) (deltaAt τ P ap Q am) =
        ((Formalism.GradedWeylDivisibility.fockQ (Formalism.GradedWeylDivisibility.hw ℚ le_rfl fun s : Fin P => ap s) (Formalism.GradedWeylDivisibility.hw ℚ le_rfl fun s : Fin P => ap s) :
            ℝ) : ℂ) *
          ((Formalism.GradedWeylDivisibility.fockQ (Formalism.GradedWeylDivisibility.hw ℚ le_rfl fun s : Fin Q => am s)
            (Formalism.GradedWeylDivisibility.hw ℚ le_rfl fun s : Fin Q => am s) : ℝ) : ℂ) ∧
      deltaAt (D := D) (m := m) (n := n) τ P ap Q am ∈ supported ℂ {v : FVar D m n | v.1 = τ} := by
  unfold deltaAt
  have h1 : P ≤ m := le_trans (Nat.le_add_right P Q) hm
  have hP := plusPart_eq (D := D) τ h1 hPn ap
  have hM := minusPart_pm (D := D) τ P hm hQn am
  have hAB : Disjoint {v : FVar D m n | v.1 = τ ∧ (v.2.1 : ℕ) < P} {v : FVar D m n | v.1 = τ ∧ P ≤ (v.2.1 : ℕ)} := by
    rw [Set.disjoint_left]
    rintro v ⟨-, hv1⟩ ⟨-, hv2⟩
    omega
  have hPmem := psiP_mem_supported (D := D) τ h1 hPn (Formalism.GradedWeylDivisibility.hw ℚ le_rfl (fun s : Fin P => ap s))
  rw [← hP] at hPmem
  have hMmem := hM.mem (psiM_mem (D := D) τ P hm hQn (Formalism.GradedWeylDivisibility.hw ℚ le_rfl (fun s : Fin Q => am s)))
  refine ⟨?_, ?_⟩
  · rw [fockF_mul_of_disjoint hAB hPmem hMmem, fockF_pm hM, hP, fockF_psiP, fockF_psiM]
  · exact mul_mem (MvPolynomial.supported_mono (fun v hv => hv.1) hPmem)
      (MvPolynomial.supported_mono (fun v hv => hv.1) hMmem)
end Formalism.IndefR.Fock.DeltaPf
