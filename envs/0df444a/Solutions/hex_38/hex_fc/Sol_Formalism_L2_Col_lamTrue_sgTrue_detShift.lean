-- Prove2me | solution 1 for Formalism.L2.Col.lamTrue_sgTrue_detShift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:57:28.480217+00:00
-- url     : https://prove2.me/submissions/f891d342-12ca-4f53-885e-b1d3b67e2204

import Mathlib
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_11.hex_6f.Thm_Formalism_L2_Col_RowPar_eAt_of
import Theorems.hex_86.hex_1e.Thm_Formalism_L2_Col_RowPar_sgHC_e
import Theorems.hex_50.hex_1b.Thm_Formalism_L2_Col_RowPar_sgTrue_eq
import Theorems.hex_34.hex_f4.Thm_Formalism_L2_Col_Wts_lamN_eq
import Theorems.hex_0f.hex_ed.Thm_Formalism_L2_Col_Wts_lamTrue_eq
import Theorems.hex_ab.hex_70.Thm_Formalism_L2_Col_divmod
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Word : Type} {R : Ranks} (W : Wts X Word R)
namespace Formalism.L2.Col
theorem _root_.solution (hW : W.Ok) (u : Word) (τ : X.Tau) :
    (W.lamTrue u R.m τ).detShift = (W.sgTrue τ).detShift := by
  have hm := R.two_le_m
  have hk : 1 ≤ R.k := by have := R.m_add_three_le_k; omega
  have ht : 1 ≤ R.t := R.t_odd.pos
  have hmul : R.m * (R.t + 1) = (R.m - 1) * (R.t + 1) + (R.t + 1) := by
    rw [← Nat.succ_mul]; congr 1; omega
  have hN : R.N R.m = R.k + (R.m - 1) * (R.t + 1) + R.t + 1 := by unfold Ranks.N; rw [hmul]; ring
  have hN1 : 0 < R.N R.m := by omega
  have hN2 : 0 < R.N R.m - 1 := by omega
  unfold DomWeight.detShift
  rw [dif_pos hN1, dif_pos hN2]
  apply Int.cast_injective (α := ℚ)

  rw [Wts.lamTrue_eq, Wts.lamN_eq W u le_rfl]
  have hlt : ¬ R.N R.m - 1 < R.k := by omega
  rw [dif_neg hlt]
  have e1 : (R.N R.m - 1 - R.k) / (R.t + 1) = R.m - 1 := by
    have : R.N R.m - 1 - R.k = (R.m - 1) * (R.t + 1) + R.t := by omega
    rw [this]
    exact (divmod (R.t + 1) (R.m - 1) R.t (by omega)).1
  simp only [e1]

  obtain ⟨P, hP⟩ := hW.row_ok τ
  have hrow : (W.hc u τ).e = P.e := by
    have := congrArg RowPar.e ((hW.hc_row u τ).trans hP.symm)
    simpa [RowPar.of] using this
  rw [hrow]
  show _ = (((W.row τ).sgTrue.w ⟨R.N R.m - 1 - 1, by omega⟩ : ℤ) : ℚ)
  rw [← hP, RowPar.sgTrue_eq]
  have hi : R.N R.m - 1 - 1 = R.k - 1 + (R.m - 1) * (R.t + 1) + R.t := by omega
  simp only [hi]
  rw [RowPar.sgHC_e _ (R.m - 1) R.t ht le_rfl, RowPar.eAt_of P (by omega)]
  unfold rhoVec wG RowPar.sh
  have c1 : ((R.N R.m - 1 : ℕ) : ℚ) = (R.k : ℚ) + ((R.m : ℚ) - 1) * ((R.t : ℚ) + 1) + R.t := by
    rw [hN]; push_cast [Nat.cast_sub (by omega : 1 ≤ R.m)]; ring
  have c2 : ((R.k - 1 + (R.m - 1) * (R.t + 1) + R.t : ℕ) : ℚ) = (R.k : ℚ) - 1 + ((R.m : ℚ) - 1) * ((R.t : ℚ) + 1) + R.t := by
    push_cast [Nat.cast_sub hk, Nat.cast_sub (by omega : 1 ≤ R.m)]; ring
  rw [c1, c2]
  push_cast [Nat.cast_sub (by omega : 1 ≤ R.m)]
  ring
end Formalism.L2.Col
