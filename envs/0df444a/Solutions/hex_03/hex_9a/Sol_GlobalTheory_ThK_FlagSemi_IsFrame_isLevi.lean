-- Prove2me | solution 1 for GlobalTheory.ThK.FlagSemi.IsFrame.isLevi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:34:38.455808+00:00
-- url     : https://prove2.me/submissions/c7f64bb9-1afa-4eb9-8aa9-4cd999ec4541

import Mathlib
import Definitions.hex_ba.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainEmbZero
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_b1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementForm
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_b8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainEmbSuccMulVec
import Theorems.hex_bf.hex_c9.Thm_P2M_GlobalTheory_ThK_FlagSemi_IsProj_levi_mul___2ff343648306
import Theorems.hex_7c.hex_1b.Thm_GlobalTheory_ThK_FlagSemi_IsProj_levi_fix
import Theorems.hex_90.hex_40.Thm_P2M_GlobalTheory_ThK_FlagSemi_IsFrame__x_756c661e56c6
import Theorems.hex_ce.hex_40.Thm_P2M_GlobalTheory_ThK_FlagSemi_IsFrame__y_4e73f9096b30
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT
open GlobalTheory.LeviUnitary
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FlagSemi
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n m : ℕ} {J : Matrix (Fin n) (Fin n) E} {J₁ : Matrix (Fin m) (Fin m) E} {H : Plane E n m}
  {π : Matrix (Fin m) (Fin n) E}
namespace GlobalTheory.ThK.FlagSemi
namespace IsFrame
theorem _root_.solution {Y : Spc F E n} {Y₁ : Spc F E m} (h : IsFrame σ Y.J Y₁.J H π) (g : UA σ Y₁.J) :
    IsLevi (W₁ := Y₁) H 1 g (h.1.levi g) :=
  ⟨by rw [Units.val_one, one_smul]; exact h.1.levi_fix g h.πx,
    by rw [inv_one, Units.val_one, map_one, one_smul]; exact h.1.levi_fix g h.πy, h.1.levi_mul_ι g⟩
end IsFrame
end GlobalTheory.ThK.FlagSemi
