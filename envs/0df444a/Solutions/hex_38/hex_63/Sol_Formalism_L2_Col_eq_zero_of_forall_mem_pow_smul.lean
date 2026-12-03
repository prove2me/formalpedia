-- Prove2me | solution 1 for Formalism.L2.Col.eq_zero_of_forall_mem_pow_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:46:56.170529+00:00
-- url     : https://prove2.me/submissions/baea4060-c99a-408f-988b-2e11f73103ea

import Mathlib
import Definitions.hex_f1.hex_15.Def_Formalism_GL3MeanSquares_RationalMatrixPrimeOrderBound
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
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
theorem _root_.solution [IsDomain O] [IsNoetherianRing O] [Module.IsTorsionFree O V]
    {w : Ideal O} (hw : w ≠ ⊤) {N : Submodule O V} (hN : N.FG) {x : V}
    (hx : ∀ r : ℕ, x ∈ w ^ r • N) : x = 0 := by
  have hxN : x ∈ N := by simpa using hx 0
  have : Module.Finite O N := Module.Finite.iff_fg.mpr hN
  have key := Ideal.iInf_pow_smul_eq_bot_of_isTorsionFree (M := N) w hw
  have : (⟨x, hxN⟩ : N) ∈ (⨅ i : ℕ, w ^ i • (⊤ : Submodule O N)) := by
    rw [Submodule.mem_iInf]
    intro i
    have h1 : x ∈ Submodule.map N.subtype (w ^ i • (⊤ : Submodule O N)) := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
      exact hx i
    obtain ⟨y, hy, hyx⟩ := h1
    have : y = ⟨x, hxN⟩ := Subtype.ext hyx
    rwa [← this]
  rw [key, Submodule.mem_bot] at this
  exact congrArg Subtype.val this
end Formalism.L2.Col
