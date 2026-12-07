-- Prove2me | solution 1 for GlobalTheory.T.unipotent_radical_cube_vanishes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:38:40.377068+00:00
-- url     : https://prove2.me/submissions/586c2c6e-7799-4e93-b13e-4ebcde234ba7

import Mathlib
import Definitions.hex_6b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalCubeVanishes
import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_f7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalMeasurable
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_22.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIsClosed
import Definitions.hex_29.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarRightInvariantCompact
import Definitions.hex_8b.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemUnipFix
import Definitions.hex_7a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalCubeVanishesStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_11.hex_6f.Thm_GlobalTheory_ThK_LemF_QuotInv_UnipInv_unip_sub_one_pow_three


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n n₁ : ℕ) (Y : Spc F E n) (Y₁ : Spc F E n₁) (H : Plane E n n₁) (i₀ i₁ r s : ℕ), (∀ e, σ (σ e) = e) →
    Y.IsHerm σ B r s → H.IsAdapted σ B Y Y₁ i₀ i₁ → ∀ g : UA σ Y.J, g ∈ unip σ Y H → (mat g - 1) ^ 3 = 0 := by
  first | exact @GlobalTheory.ThK.LemF.QuotInv.UnipInv.unip_sub_one_pow_three | exact GlobalTheory.ThK.LemF.QuotInv.UnipInv.unip_sub_one_pow_three | (intros; apply GlobalTheory.ThK.LemF.QuotInv.UnipInv.unip_sub_one_pow_three <;> assumption)
end _root_.GlobalTheory.T
