-- Prove2me | solution 1 for Formalism.L2.Col.GSDBC.lift_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:30:48.789093+00:00
-- url     : https://prove2.me/submissions/efb529b3-2265-417a-8928-a553aaa30336

import Mathlib
import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert
import Definitions.hex_66.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HfsAevalRestrict
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
import Theorems.hex_d7.hex_52.Thm_Formalism_L2_Col_GSDBC_lift_add
import Theorems.hex_fa.hex_b8.Thm_Formalism_L2_Col_GSDBC_lift_smul
import Theorems.hex_cb.hex_fc.Thm_Formalism_L2_Col_GSDBC_lift_zero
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
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
variable {K L : Type} [Field K] [NumberField K] [StarRing K] [Field L] [NumberField L] [StarRing L] (ι : K →+* L)
open Formalism.L2.Col.GSDBC
variable {ι} {S : GSD K} {S' : GSD L} (b : GSDBC ι S S')
namespace Formalism.L2.Col.GSDBC
theorem _root_.solution {α : Type} (s : Finset α) (a : α → K) (φ : α → S.EqFun) :
    b.lift (∑ x ∈ s, a x • φ x) = ∑ x ∈ s, ι (a x) • b.lift (φ x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, b.lift_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, b.lift_add, b.lift_smul, ih]
end Formalism.L2.Col.GSDBC
