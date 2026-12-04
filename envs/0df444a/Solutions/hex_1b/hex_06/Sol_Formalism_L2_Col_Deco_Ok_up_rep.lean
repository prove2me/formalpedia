-- Prove2me | solution 1 for Formalism.L2.Col.Deco.Ok.up_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:24:09.650237+00:00
-- url     : https://prove2.me/submissions/dae8395a-3bee-4a5f-84b3-c17dce45bf7b

import Mathlib
import Definitions.hex_0f.hex_28.Def_Formalism_LocalToGlobal_Columns_AtTOwedU
import Definitions.hex_23.hex_33.Def_Formalism_LocalToGlobal_Columns_AtTOwedV
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_01.hex_87.Thm_Formalism_L2_Col_Deco_up_congr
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
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace Deco.Ok
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) (P : ST) (q : 𝓞 E) {Q : HeightOneSpectrum (𝓞 E)}
    (hQ : Q ≠ P.1) {x : Sp E n} (hx : x ∈ d.N) (hfx : d.f P x = 1) :
    ∃ y ∈ Q.asIdeal • d.N, y ∈ d.N ∧ d.f P y = 1 ∧ d.up P q x = d.up P q y := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_coprime hQ
  have hmk : Ideal.Quotient.mk P.1.asIdeal a = 1 := by
    rw [← map_one (Ideal.Quotient.mk P.1.asIdeal), Ideal.Quotient.eq, ← hab]
    simpa using Ideal.neg_mem_iff _ |>.2 hb
  refine ⟨a • x, Submodule.smul_mem_smul ha hx, d.N.smul_mem a hx, ?_, ?_⟩
  · rw [hd.f_smul P a x (le_locP _ _ hx), hmk, hfx, one_mul]
  · apply Deco.up_congr
    have : x - a • x = b • x := by
      rw [show b = 1 - a by rw [← hab]; ring, sub_smul, one_smul]
    rw [this]
    exact Submodule.smul_mem_smul hb hx
end Deco.Ok
end Formalism.L2.Col
