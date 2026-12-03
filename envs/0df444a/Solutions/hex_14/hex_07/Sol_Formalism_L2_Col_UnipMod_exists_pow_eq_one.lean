-- Prove2me | solution 1 for Formalism.L2.Col.UnipMod.exists_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:02:00.084153+00:00
-- url     : https://prove2.me/submissions/04d74b98-9c0f-47b8-8776-870bbf92e6c8

import Mathlib
import Definitions.hex_f1.hex_15.Def_Formalism_GL3MeanSquares_RationalMatrixPrimeOrderBound
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Theorems.hex_e7.hex_11.Thm_Formalism_L2_Col_UnipMod_exists_pow_mem_princLev
import Theorems.hex_be.hex_78.Thm_Formalism_L2_Col_princLev_torsion
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module
variable {O E V : Type} [CommRing O] [Field E] [Algebra O E]
  [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]
namespace Formalism.L2.Col
namespace UnipMod
theorem _root_.solution [IsDomain O] [IsNoetherianRing O] [Module.IsTorsionFree O V]
    {w : Ideal O} (hw : w ≠ ⊤) {N : Submodule O V} (hN : N.FG)
    (hspan : Submodule.span E (N : Set V) = ⊤) {γ : V ≃ₗ[E] V}
    {g : ℕ} (hg : g.Prime) (hgw : (g : O) ∈ w) (h : UnipMod w N γ) (hfin : IsOfFinOrder γ) :
    ∃ a : ℕ, γ ^ g ^ a = 1 := by
  obtain ⟨b, hb⟩ := h.exists_pow_mem_princLev hg hgw
  obtain ⟨e, m, hm, hord⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (n := orderOf γ) hfin.orderOf_pos.ne' g hg.ne_one
  refine ⟨b + e, ?_⟩
  have hmem : γ ^ g ^ (b + e) ∈ princLev w N := by
    rw [pow_add, pow_mul]; exact pow_mem hb _
  refine princLev_torsion hw hN hspan hmem (m := m) ?_ ?_
  · have hc : IsCoprime (m : ℤ) (g : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hg).mpr hm).symm
    obtain ⟨u, v, huv⟩ := hc
    refine ⟨(u : O), ?_⟩
    have : (u : O) * (m : O) - 1 = -((v : O) * (g : O)) := by
      have h3 : ((u * m + v * g : ℤ) : O) = 1 := by rw [huv]; simp
      push_cast at h3
      rw [← h3]; ring
    rw [this]
    exact neg_mem (Ideal.mul_mem_left _ _ hgw)
  · rw [← pow_mul, pow_add, mul_assoc, ← hord, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
end UnipMod
end Formalism.L2.Col
