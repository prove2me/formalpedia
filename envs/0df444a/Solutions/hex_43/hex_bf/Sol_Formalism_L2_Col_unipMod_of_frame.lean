-- Prove2me | solution 1 for Formalism.L2.Col.unipMod_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:51:07.281704+00:00
-- url     : https://prove2.me/submissions/6e62eb48-370e-4857-90b9-5ee3af222973

import Mathlib
import Definitions.hex_f1.hex_15.Def_Formalism_GL3MeanSquares_RationalMatrixPrimeOrderBound
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Theorems.hex_a8.hex_af.Thm_Formalism_L2_Col_coe_mem_stabEnd
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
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
theorem _root_.solution {w : Ideal O} {N : Submodule O V} {n : ℕ} {be : V → Fin n → O ⧸ w}
    (hbe : IsFrameMod w N be) {γ : V ≃ₗ[E] V} (hγ : γ ∈ autLat N)
    {h : Matrix (Fin n) (Fin n) (O ⧸ w)} (hh : IsNilpotent (h - 1))
    (hγh : ∀ x ∈ N, be (γ x) = h.mulVec (be x)) : UnipMod w N γ := by
  obtain ⟨r, hr⟩ := hh
  refine ⟨hγ, r, fun x hx => ?_⟩
  set X : Module.End E V := ((γ : V →ₗ[E] V) : Module.End E V) - 1 with hX
  have hXs : X ∈ stabEnd N := sub_mem (coe_mem_stabEnd hγ) (one_mem _)
  have key : ∀ (s : ℕ), ∀ x ∈ N, be ((X ^ s) x) = ((h - 1) ^ s).mulVec (be x) := by
    intro s
    induction s with
    | zero => intro x _; simp
    | succ s ih =>
      intro x hx
      rw [pow_succ, Module.End.mul_apply, ih _ (hXs x hx)]
      have : X x = γ x - x := rfl
      rw [this, hbe.sub (autLat_apply hγ hx) hx, hγh x hx, pow_succ, ← Matrix.mulVec_mulVec,
        Matrix.sub_mulVec, Matrix.one_mulVec]
  refine hbe.ker _ (pow_mem hXs r x hx) ?_
  rw [key r x hx, hr, Matrix.zero_mulVec]
end Formalism.L2.Col
