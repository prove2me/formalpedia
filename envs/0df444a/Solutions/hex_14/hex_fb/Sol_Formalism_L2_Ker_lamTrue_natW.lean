-- Prove2me | solution 1 for Formalism.L2.Ker.lamTrue_natW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:37:11.776216+00:00
-- url     : https://prove2.me/submissions/8b539af3-1929-459f-9c3b-5c9653919d72

import Mathlib
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Theorems.hex_89.hex_20.Thm_Formalism_L2_Ker_nuLast_eq
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_29.hex_a4.Thm_Formalism_L2_Col_Wts_lamTrue_new
import Theorems.hex_92.hex_06.Thm_Formalism_L2_Col_Wts_lamTrue_old
import Theorems.hex_4c.hex_a3.Thm_Formalism_L2_Col_Wts_nuW_eq_true
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Host Formalism.FrobeniusOrbits
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
namespace Formalism.L2.Ker
theorem _root_.solution (u : Pr.Word) {i : ℕ} (hi : i < R.m) (τ : X.Tau) (r : Fin (R.N (i + 1))) :
    (W.lamTrue u (i + 1) τ).natW r = extNu (R.N (i + 1)) (fun τ r => (W.lamTrue u i τ).natW r + nuLast W u i τ) τ r := by
  have hN : 0 < R.N i := R.N_pos i
  have hN' : 0 < R.N (i + 1) := R.N_pos (i + 1)
  have hlt : R.N i < R.N (i + 1) := by unfold Ranks.N; rw [Nat.succ_mul]; omega
  have d' : (W.lamTrue u (i + 1) τ).detShift = (W.lamTrue u (i + 1) τ).w ⟨R.N (i + 1) - 1, by omega⟩ := by
    unfold DomWeight.detShift
    exact dif_pos hN'
  have d0 : (W.lamTrue u i τ).detShift = (W.lamTrue u i τ).w ⟨R.N i - 1, by omega⟩ := by
    unfold DomWeight.detShift
    exact dif_pos hN
  have dn : (W.nuW u (i + 1) τ).detShift = (W.nuW u (i + 1) τ).w (⟨R.N i - 1, by omega⟩ : Fin (R.N i)) := by
    unfold DomWeight.detShift
    exact dif_pos hN
  have e' := W.lamTrue_new u hi τ ⟨R.N (i + 1) - 1, by omega⟩ (by show ¬ R.N (i + 1) - 1 < R.N i; omega)
  have en := W.nuW_eq_true u hi τ ⟨R.N i - 1, by omega⟩
  have hl := nuLast_eq W u i hi τ
  unfold DomWeight.natW extNu
  by_cases h : r.1 < R.N i
  · rw [dif_pos h]
    have eo := W.lamTrue_old u hi τ r h
    have hanti : (W.lamTrue u i τ).w ⟨R.N i - 1, by omega⟩ ≤ (W.lamTrue u i τ).w ⟨r.1, h⟩ :=
      (W.lamTrue u i τ).anti (by show r.1 ≤ R.N i - 1; omega)
    have key : (W.lamTrue u (i + 1) τ).w r - (W.lamTrue u (i + 1) τ).detShift =
        ((W.lamTrue u i τ).w ⟨r.1, h⟩ - (W.lamTrue u i τ).detShift) + (nuLast W u i τ : ℤ) := by
      have : (((W.lamTrue u (i + 1) τ).w r - (W.lamTrue u (i + 1) τ).detShift : ℤ) : ℚ) =
          ((((W.lamTrue u i τ).w ⟨r.1, h⟩ - (W.lamTrue u i τ).detShift) + (nuLast W u i τ : ℤ) : ℤ) : ℚ) := by
        rw [hl, dn, d', d0]
        push_cast
        rw [eo, e', en]
        ring
      exact_mod_cast this
    rw [key]
    show (_ : ℤ).toNat = ((W.lamTrue u i τ).w ⟨r.1, h⟩ - (W.lamTrue u i τ).detShift).toNat + nuLast W u i τ
    rw [d0]
    omega
  · rw [dif_neg h]
    have eo := W.lamTrue_new u hi τ r h
    have key : (W.lamTrue u (i + 1) τ).w r - (W.lamTrue u (i + 1) τ).detShift = 0 := by
      have : (((W.lamTrue u (i + 1) τ).w r - (W.lamTrue u (i + 1) τ).detShift : ℤ) : ℚ) = ((0 : ℤ) : ℚ) := by
        rw [d']
        push_cast
        rw [eo, e']
        ring
      exact_mod_cast this
    rw [key]
    rfl
end Formalism.L2.Ker
