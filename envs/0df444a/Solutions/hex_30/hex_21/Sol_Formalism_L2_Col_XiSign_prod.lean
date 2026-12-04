-- Prove2me | solution 1 for Formalism.L2.Col.XiSign.prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:37:40.06724+00:00
-- url     : https://prove2.me/submissions/0c7723f6-86c2-45d7-bcf2-7ec6858e6325

import Mathlib
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks}
open Classical
namespace Formalism.L2.Col
namespace XiSign
theorem _root_.solution {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {ξ : Chr X.F X.E X.K}
    (h : XiSign Pr sel ξ) (ε : ℤˣ) :
    (∏ w : uSG Pr.vGs (QE sel ξ), if w.1 ∈ Pr.vGs then (1 : X.Kˣ) else resChar ξ w.1 (sgnU _ ε)) = 1 := by
  rcases Int.units_eq_one_or ε with he | he
  · refine Finset.prod_eq_one fun w _ => ?_
    rw [he, map_one, map_one, ite_self]
  · have h1 : ∀ w : HeightOneSpectrum (𝓞 X.E), sgnU (𝓞 X.E ⧸ w.asIdeal) ε = -1 := by
      intro w
      rw [he]
      apply Units.ext
      simp [sgnU]
    simp only [h1]
    rw [Finset.prod_coe_sort (uSG Pr.vGs (QE sel ξ))
      (fun w => if w ∈ Pr.vGs then (1 : X.Kˣ) else resChar ξ w (-1)), Finset.prod_ite, Finset.prod_const_one, one_mul]
    have h2 : (uSG Pr.vGs (QE sel ξ)).filter (fun w => ¬ w ∈ Pr.vGs) = QE sel ξ \ Pr.vGs := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      tauto
    rw [h2]
    exact h
end XiSign
end Formalism.L2.Col
