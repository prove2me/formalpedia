-- Prove2me | solution 1 for Formalism.L2.DIV.Test3.example_card_types_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:11:10.780625+00:00
-- url     : https://prove2.me/submissions/acabe1fe-8527-4c44-9a4c-e914388373aa

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
import Theorems.hex_9c.hex_6f.Thm_Formalism_L2_DIV_InertDat3_excl3
import Theorems.hex_a2.hex_df.Thm_Formalism_L2_DIV_InertDat3_diffAt_of_mem_ixFin3
import Theorems.hex_5b.hex_78.Thm_Formalism_L2_DIV_Test3_tD_ok
import Theorems.hex_96.hex_f5.Thm_Formalism_L2_DIV_Test3_tD_inertTypeEigenspaceSum_eq_top
import Theorems.hex_60.hex_f9.Thm_Formalism_L2_DIV_Test3_tD_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b8.hex_9f.Thm_Formalism_L2_DIV_Test_tB_resSet
import Theorems.hex_dd.hex_bb.Thm_Formalism_L2_DIV_Test_tB_res_eq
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Test3
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Col Formalism.L2.NCov Formalism.L2.DIV Formalism.L2.DIV.Test
namespace Formalism.L2.DIV.Test3
theorem _root_.solution : Fintype.card exampleRationalFamily.base3.Ix = 1 := by
  haveI : FiniteDimensional ℚ tB.S.Forms := Module.Finite.of_basis tB.S.basis
  have hbot : tB.inV0 (Lvl.full tX) ⊥ = ⊥ := by
    have h0 : (fun _ : Unit => (0 : ℚ[X])) ≠ fun _ => 1 := fun e => zero_ne_one (congrFun e ())
    have hpart : tB.partF (fun _ : Unit => (0 : ℚ[X])) = ⊥ := by
      by_contra hne
      exact h0 (tB_res_eq hne)
    have hnot : (fun _ : Unit => (0 : ℚ[X])) ∉ tB.resSet tX := by
      rw [tB_resSet]
      exact h0
    simp only [BlockDat.resSet, Set.mem_setOf_eq, not_and, not_not] at hnot
    rw [← hpart]
    exact hnot (fun P0 hP0 => (hP0 (Set.mem_range.mpr ⟨(), rfl⟩)).elim)
  have huniq : ∀ p ∈ tD.ixFin3 tX, p = p1 := by
    intro p hp
    by_contra hne
    have hd := tD.diffAt_of_mem_ixFin3 hp tD_mem hne
    have hdis : Disjoint (tD.inertTypeEigenspaceSum p) (tD.inertTypeEigenspaceSum p1) :=
      disjoint_eigSum (op := tD.opAll) tD_ok.comm (C := tD.HasRes3 p) (C' := tD.HasRes3 p1)
        (fun x h h' => tD.excl3 hd x h h')
    rw [tD_inertTypeEigenspaceSum_eq_top, disjoint_top] at hdis
    have hr := tD.mem_resSet3_of_mem_ixFin3 hp
    simp only [InertDat3.resSet3, Set.mem_setOf_eq] at hr
    apply hr.2.2
    rw [hdis, hbot]
  have hset : tD.ixFin3 tX = {p1} := by
    ext p
    rw [Finset.mem_singleton]
    exact ⟨huniq p, fun e => e ▸ tD_mem⟩
  show Fintype.card ↥(tD.ixFin3 tX) = 1
  rw [Fintype.card_coe, hset, Finset.card_singleton]
end Formalism.L2.DIV.Test3
