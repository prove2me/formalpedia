-- Prove2me | solution 1 for GlobalTheory.SplitLval.npow_splitPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:41:36.909062+00:00
-- url     : https://prove2.me/submissions/82e55249-d4f5-4b25-9c74-3e75e49397f4

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_e1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarModelUnitaryAction
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLFactorUnramifiedCharacter
import Theorems.hex_5c.hex_16.Thm_GlobalTheory_LFun_SplitTie_qV_splitPrime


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
open Formalism.UG (IsUnifV qV)
noncomputable section
open GlobalTheory GlobalTheory.SplitLval
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.SplitLval
theorem _root_.solution {v : Pl F} (t : E →ₐ[F] Fv F v) (z : ℂ) : GlobalTheory.LFun.npow (splitPrime t) z = (qV F v : ℂ) ^ z := by
  rw [GlobalTheory.LFun.npow, ← GlobalTheory.LFun.SplitTie.qV_splitPrime t]; rfl
end GlobalTheory.SplitLval
