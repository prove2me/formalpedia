-- Prove2me | Definitions.hex_af.hex_e0.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_FixedOfMem
-- name    : Development_WeilBound_ThetaLifts_Reductions_WeilPairs_FixedOfMem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:19:27.009593+00:00
-- url     : https://prove2.me/theorems/afe0230d-452c-5f5a-bffc-c2a25118ee5d
-- title:
--   Fixed Of Mem
-- statement:
--   Definitions and structural lemmas for Fixed Of Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/FixedOfMem.lean

import Definitions.hex_20.hex_ad.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_MemSEOfFin
import Definitions.hex_c4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaCmType
import Definitions.hex_23.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankSmulMemAdelesFiniteMultipleOfTensorCongru
import Definitions.hex_a2.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIntegralTensorAdeleMultiples
import Definitions.hex_f7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerOfAlgebraMapMemAdelesFiniteMultiple
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_49.hex_cc.Thm_GlobalTheory_HeckeExtend_one_mem_SE
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul


set_option autoImplicit false
noncomputable section
open scoped TensorProduct Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF Formalism.IndefR.LiftF
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HeckeExtend GlobalTheory.HeckeExtend.AtInf GlobalTheory.SplitDetCharF
namespace PositivityTheory.ThKW.Eta
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def UI (σ : E →ₐ[F] E) : Subgroup (AF F ⊗[F] E)ˣ where
  carrier := {x | x ∈ GF F E ∧ (∀ e, IsSplitIdemF σ e → e * (x : AF F ⊗[F] E) = e) ∧
    (x : AF F ⊗[F] E) ∈ SE F E ∧ ((x⁻¹ : (AF F ⊗[F] E)ˣ) : AF F ⊗[F] E) ∈ SE F E}
  one_mem' := ⟨one_mem _, fun e _ => mul_one e, one_mem_SE, by rw [inv_one]; exact one_mem_SE⟩
  mul_mem' {x y} hx hy := ⟨mul_mem hx.1 hy.1,
    fun e he => by rw [Units.val_mul, ← mul_assoc, hx.2.1 e he, hy.2.1 e he],
    SE_mul hx.2.2.1 hy.2.2.1, by rw [mul_inv_rev]; exact SE_mul hy.2.2.2 hx.2.2.2⟩
  inv_mem' {x} hx := ⟨inv_mem hx.1, fun e he => by
    conv_lhs => rw [← hx.2.1 e he]
    rw [mul_assoc, Units.mul_inv, mul_one], hx.2.2.2, by rw [inv_inv]; exact hx.2.2.1⟩
end PositivityTheory.ThKW.Eta
namespace PositivityTheory.ThKW
open Eta
end PositivityTheory.ThKW
end


