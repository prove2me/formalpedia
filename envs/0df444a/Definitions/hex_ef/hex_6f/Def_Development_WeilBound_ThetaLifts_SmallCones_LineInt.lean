-- Prove2me | Definitions.hex_ef.hex_6f.Def_Development_WeilBound_ThetaLifts_SmallCones_LineInt
-- name    : Development_WeilBound_ThetaLifts_SmallCones_LineInt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:08:12.48456+00:00
-- url     : https://prove2.me/theorems/ef6fc37f-e6d8-5474-9961-f2d230069e9b
-- title:
--   Line Int
-- statement:
--   Definitions and structural lemmas for Line Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/LineInt.lean

import Definitions.hex_58.hex_ff.Def_Development_WeilBound_ThetaLifts_SmallCones_NormPiInfSmul
import Definitions.hex_b3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleFormAdelicThetaSum
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_bb.hex_9a.Thm_GlobalTheory_ThK_Dbl_Dense_pureA_add
import Theorems.hex_b1.hex_19.Thm_GlobalTheory_ThK_Dbl_Dense_pureA_smul
import Theorems.hex_15.hex_df.Thm_GlobalTheory_ThK_Dbl_Dense_pureA_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open scoped TensorProduct NNReal ENNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField.mixedEmbedding
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.HeisSchA PositivityTheory.ThKCT.Ad PositivityTheory.ThKEst
open GlobalTheory.Doubling (absE)
namespace Line
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {X : Spc F E n} {W : Spc F E d}
def soSub (B : Base F E) (M : Model σ X W) : Submodule ℂ ((Fin n × Fin d → Af F) → ℂ) where
  carrier := soFin B M
  zero_mem' := ⟨zero_mem _, fun f => by rw [GlobalTheory.ThK.Dbl.Dense.pureA_zero]; exact zero_mem _⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun f => by rw [GlobalTheory.ThK.Dbl.Dense.pureA_add]; exact add_mem (ha.2 f) (hb.2 f)⟩
  smul_mem' c a ha := ⟨Submodule.smul_mem _ _ ha.1, fun f => by
    rw [GlobalTheory.ThK.Dbl.Dense.pureA_smul]; exact Submodule.smul_mem _ _ (ha.2 f)⟩
end Line
open Line
end PositivityTheory.ThKCT
end


