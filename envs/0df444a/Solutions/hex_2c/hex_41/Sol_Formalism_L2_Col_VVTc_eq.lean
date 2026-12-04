-- Prove2me | solution 1 for Formalism.L2.Col.VVTc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:47:50.061197+00:00
-- url     : https://prove2.me/submissions/5b8a4e2f-feae-4e49-9c53-1deebebc1673

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Theorems.hex_f3.hex_87.Thm_Formalism_L2_Col_seenC_T_mem
import Theorems.hex_8c.hex_18.Thm_Formalism_L2_Col_seenBarC_T_mem
import Theorems.hex_ee.hex_76.Thm_Formalism_L2_Col_seenC_of_one
import Theorems.hex_0a.hex_54.Thm_Formalism_L2_Col_tauOfC_unique
import Theorems.hex_2e.hex_58.Thm_Formalism_L2_Col_pullW_tauOfC
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem
import Theorems.hex_2e.hex_06.Thm_Formalism_L2_Col_mem_VVTc
import Theorems.hex_d0.hex_b5.Thm_Formalism_L2_Col_topsP_of_seenC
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
variable {X : Fields} {Pr : Primes X}
variable [Nonempty X.Tau]
variable {R : Ranks} (W : Wts X Pr.Word R)
open Classical
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K)) :
    VVTc W u w =
      if seenC Pr u w then Finset.univ.filter fun P : {P // P ∈ Pr.vT u} => tauOfC w P.1 ∈ W.tops else ∅ := by
  split_ifs with h
  · ext P
    rw [mem_VVTc, topsP_of_seenC W hPr u w h, Finset.mem_filter]
    constructor
    · rintro ⟨τ, hτ, e⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [tauOfC_unique hX hPr u w (h.T_mem hX hPr) P (Or.inl e)]
      exact hτ
    · rintro ⟨-, hτ⟩
      exact ⟨_, hτ, pullW_tauOfC hX hPr u w h P⟩
  · ext P
    rw [mem_VVTc]
    simp only [Finset.notMem_empty, iff_false]
    rintro ⟨τ, -, e⟩
    exact h (seenC_of_one hPr (τ := τ) (by rw [e]; exact P.2))
end Formalism.L2.Col
