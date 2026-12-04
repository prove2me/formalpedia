-- Prove2me | Definitions.hex_ec.hex_51.Def_Development_WeilBound_ThetaLifts_SmallCones_Unfold
-- name    : Development_WeilBound_ThetaLifts_SmallCones_Unfold
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T13:39:56.099488+00:00
-- url     : https://prove2.me/theorems/ec51271b-ce31-5ee0-8091-1676b9754f25
-- title:
--   Unfold
-- statement:
--   Definitions and structural lemmas for Unfold, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/Unfold.lean

import Definitions.hex_7b.hex_bc.Def_Development_WeilBound_ThetaLifts_SmallCones_FcCols
import Definitions.hex_13.hex_93.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfMain
import Definitions.hex_20.hex_ac.Def_Development_WeilBound_ThetaLifts_SmallCones_StabDec
import Definitions.hex_74.hex_6c.Def_Development_WeilBound_ThetaLifts_SmallCones_IdeleTop
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_5c.hex_d2.Thm_PositivityTheory_ThKCT_Fr_mat_cancel
import Theorems.hex_1c.hex_42.Thm_PositivityTheory_ThKCT_Fr_mat_mul
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Fr Unf
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def fixQ {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (x : Fin n → E) : Subgroup (UA σ J) where
  carrier := {δ | δ ∈ ratU σ J ∧ mat δ *ᵥ incV F x = incV F x}
  one_mem' := ⟨Subgroup.one_mem _, Matrix.one_mulVec _⟩
  mul_mem' := fun ha hb => ⟨Subgroup.mul_mem _ ha.1 hb.1, by rw [mat_mul, ← Matrix.mulVec_mulVec, hb.2, ha.2]⟩
  inv_mem' := fun {a} ha => ⟨Subgroup.inv_mem _ ha.1, by conv_lhs => rw [← ha.2, mat_cancel]⟩
end PositivityTheory.ThKCT
end


