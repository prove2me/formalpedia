-- Prove2me | solution 1 for GlobalTheory.ThKTorus.Scale.tAd_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:54:12.967794+00:00
-- url     : https://prove2.me/submissions/5ae21cf4-5ec9-4cc3-b529-a95ba837d279

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairEvaluationSelfLinearStatement
import Definitions.hex_6b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairFrameBlocksEvaluationStatement
import Definitions.hex_3a.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairFrameBlockEigenRelation
import Theorems.hex_15.hex_16.Thm_GlobalTheory_ThKTorus_Scale_tAd_mul
import Theorems.hex_55.hex_8d.Thm_GlobalTheory_ThKTorus_Scale_tAd_one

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.ThKTorus GlobalTheory.ThKTorus.Scale
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.ThKTorus.Scale
theorem _root_.solution {s : ℝ} (hs : s ≠ 0) : tAd F s⁻¹ * tAd F s = 1 := by
  rw [tAd_mul, inv_mul_cancel₀ hs, tAd_one]
end GlobalTheory.ThKTorus.Scale
