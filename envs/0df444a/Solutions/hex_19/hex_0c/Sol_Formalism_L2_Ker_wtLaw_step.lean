-- Prove2me | solution 1 for Formalism.L2.Ker.wtLaw_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:37:23.610721+00:00
-- url     : https://prove2.me/submissions/8a599305-e761-47c9-8f67-d18e1e423c74

import Mathlib
import Definitions.hex_b9.hex_83.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPOf
import Definitions.hex_79.hex_f5.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPStepCIff
import Theorems.hex_52.hex_3a.Thm_Formalism_L2_Ker_even_rankN
import Theorems.hex_29.hex_a4.Thm_Formalism_L2_Col_Wts_lamTrue_new
import Theorems.hex_4c.hex_a3.Thm_Formalism_L2_Col_Wts_nuW_eq_true
import Theorems.hex_89.hex_20.Thm_Formalism_L2_Ker_nuLast_eq
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
namespace Formalism.L2.Ker
theorem _root_.solution (u : Pr.Word) {i : ℕ} (hi : i < R.m) (e : X.Tau → ℤ) (he : ∀ τ, (e τ : ℚ) = (W.hc u τ).e ⟨i, hi⟩) :
    WtLaw (W.lamTrue u i) (W.lamTrue u (i + 1)) (nuLast W u i) e := by
  have hNi : 0 < R.N i := R.N_pos i
  have hNi1 : 0 < R.N (i + 1) := R.N_pos _
  have hlt : R.N i < R.N (i + 1) := by unfold Ranks.N; rw [Nat.succ_mul]; omega
  refine ⟨fun τ => ?_, fun τ => ?_⟩
  · rw [nuLast_eq W u i hi τ]
    have h1 : (W.nuW u (i + 1) τ).detShift = (W.nuW u (i + 1) τ).w ⟨R.N i - 1, by rw [Nat.add_sub_cancel]; omega⟩ := by
      unfold DomWeight.detShift
      exact dif_pos hNi
    have h2 : (W.lamTrue u i τ).detShift = (W.lamTrue u i τ).w ⟨R.N i - 1, by omega⟩ := by
      unfold DomWeight.detShift
      exact dif_pos hNi
    have h3 := Wts.nuW_eq_true W u hi τ ⟨R.N i - 1, by omega⟩
    unfold sExp' at h3
    rw [← he τ] at h3
    rw [h1, h2]
    obtain ⟨q, hq⟩ := even_rankN R (i + 1)
    have hq2 : R.N (i + 1) / 2 = q := by omega
    have hq3 : (R.N (i + 1) : ℚ) = q + q := by exact_mod_cast hq
    have h5 : ((((W.nuW u (i + 1) τ).w ⟨R.N i - 1, by rw [Nat.add_sub_cancel]; omega⟩ + (q : ℤ) - e τ : ℤ)) : ℚ) =
        (((W.lamTrue u i τ).w ⟨R.N i - 1, by omega⟩ : ℤ) : ℚ) := by
      push_cast
      rw [h3, hq3]
      ring
    rw [hq2]
    exact_mod_cast h5
  · have h2 : (W.lamTrue u (i + 1) τ).detShift = (W.lamTrue u (i + 1) τ).w ⟨R.N (i + 1) - 1, by omega⟩ := by
      unfold DomWeight.detShift
      exact dif_pos hNi1
    have h3 := Wts.lamTrue_new W u hi τ (⟨R.N (i + 1) - 1, by omega⟩ : Fin (R.N (i + 1)))
      (show ¬ (R.N (i + 1) - 1 < R.N i) by omega)
    unfold sExp at h3
    rw [← he τ, Nat.add_sub_cancel] at h3
    rw [h2]
    obtain ⟨q, hq⟩ := even_rankN R i
    have hq2 : R.N i / 2 = q := by omega
    have hq3 : (R.N i : ℚ) = q + q := by exact_mod_cast hq
    have h5 : (((e τ - (q : ℤ) : ℤ)) : ℚ) = ((-(W.lamTrue u (i + 1) τ).w ⟨R.N (i + 1) - 1, by omega⟩ : ℤ) : ℚ) := by
      push_cast
      rw [h3, hq3]
      ring
    rw [hq2]
    exact_mod_cast h5
end Formalism.L2.Ker
