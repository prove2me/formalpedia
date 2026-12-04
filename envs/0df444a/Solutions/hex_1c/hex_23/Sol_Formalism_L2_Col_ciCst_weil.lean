-- Prove2me | solution 1 for Formalism.L2.Col.ciCst_weil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:23:27.464476+00:00
-- url     : https://prove2.me/submissions/f2fdf7a8-eeb8-42dd-9da5-c123c7cb59a5

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_1a.hex_84.Thm_Formalism_L2_Col_ciQ_notMem_sq
import Theorems.hex_10.hex_08.Thm_Formalism_L2_Col_ciQ_mem
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_25.hex_a6.Thm_Formalism_L2_Col_ciIntAt_q
import Theorems.hex_bd.hex_08.Thm_Formalism_L2_Col_redP_natCast_eq_zero
import Theorems.hex_bb.hex_63.Thm_Formalism_L2_Col_redP_sub
import Theorems.hex_7c.hex_39.Thm_Formalism_L2_Col_ciIntAt_intCast
import Theorems.hex_7e.hex_04.Thm_Formalism_L2_Col_redP_intCast
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X}
variable {R : Ranks} (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) {SB : Finset (HeightOneSpectrum (𝓞 X.E))} (hSB : ∀ P ∈ SB, P ∈ Pr.vGs)
    (mq : ℕ → SB → X.K) {σ₀ : X.K →+* ℂ} {xi0 : X.E} (hW : Ch.WeilTied σ₀ xi0) (hxi : ∀ P ∈ SB, IntAt P xi0) :
    (ciCst Ch SB mq).WeilTied σ₀ xi0 := by
  intro P a b ha hab
  have hD : (ciCst Ch SB mq).D P = 1 := rfl
  rw [hD, pow_one] at ha hab ⊢
  have hq := ciQ_mem (E := X.E) P.1
  have hu := ciQ_notMem_sq hX hPr (hSB P.1 P.2)
  have hq0 : (qOf P.1 : X.E) ≠ 0 := ciQ_ne_zero hu
  show σ₀ (ciPsi Ch P a) = _
  unfold ciPsi
  rw [if_pos ha]
  have hpsi : psi0P Ch P.1 = Ch.psi0 ⟨P.1, hSB P.1 P.2⟩ := by
    unfold psi0P
    rw [dif_pos (hSB P.1 P.2)]
  rw [hpsi]
  apply hW
  have e1 : xi0 * ((qOf P.1 : X.E) * a) - (b : X.E) = (qOf P.1 : X.E) * (xi0 * a - (b : X.E) / (qOf P.1 : X.E)) := by
    field_simp
  have h0 : redP P.1 (xi0 * ((qOf P.1 : X.E) * a) - (b : X.E)) = 0 := by
    rw [e1, reduction_mul ciIntAt_q hab, redP_natCast_eq_zero hq, zero_mul]
  rw [redP_sub ((hxi P.1 P.2).mul ha) (ciIntAt_intCast b), reduction_mul (hxi P.1 P.2) ha, redP_intCast, sub_eq_zero] at h0
  exact h0
end Formalism.L2.Col
