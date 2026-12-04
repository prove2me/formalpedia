-- Prove2me | solution 1 for Formalism.L2.SG.DiamondFree.RamFunX.isProj_fixF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:24:51.673426+00:00
-- url     : https://prove2.me/submissions/c9408ffa-77bc-437a-8e9d-ad1c206c3106

import Mathlib
import Definitions.hex_b4.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_ClassAct
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_c0.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_DiamondFree
import Theorems.hex_f7.hex_c1.Thm_Formalism_L2_SG_DiamondFree_RamFunX_mem_fixF
import Theorems.hex_ec.hex_0f.Thm_Formalism_L2_SG_DiamondFree_RamFunX_trl_mulSingle_mul_nmF
import Theorems.hex_c5.hex_c0.Thm_Formalism_L2_SG_DiamondFree_RamFunX_nmF_apply_of_mem
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.DiamondFree
open Formalism.L2.Col Formalism.BasicNotions Formalism.HermitianLatticesTheory
open Formalism.L2.SG.DiamondFree.RamFunX
open Formalism.L2.Col.RamFun
variable (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (G : ι → Type) [∀ i, CommGroup (G i)]
  [∀ i, Fintype (G i)] (M : Type) [AddCommGroup M] [Module K M]
variable [CharZero K]
namespace Formalism.L2.SG.DiamondFree.RamFunX
theorem _root_.solution (i : ι) :
    LinearMap.IsProj (fixF K G M i) (((Fintype.card (G i) : K)⁻¹) • nmF K M (G := G) i) where
  map_mem F := by
    rw [mem_fixF]
    intro g
    rw [LinearMap.smul_apply, map_smul, ← Module.End.mul_apply, trl_mulSingle_mul_nmF]
  map_id F hF := by
    have hc : (Fintype.card (G i) : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [LinearMap.smul_apply, nmF_apply_of_mem K G M i hF, ← Nat.cast_smul_eq_nsmul K, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
end Formalism.L2.SG.DiamondFree.RamFunX
