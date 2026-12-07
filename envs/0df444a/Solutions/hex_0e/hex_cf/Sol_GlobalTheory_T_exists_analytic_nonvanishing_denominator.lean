-- Prove2me | solution 1 for GlobalTheory.T.exists_analytic_nonvanishing_denominator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:45:04.964082+00:00
-- url     : https://prove2.me/submissions/b81ac156-7dbf-4af6-8018-094280b49d1d

import Mathlib
import Definitions.hex_89.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAnalyticNonvanishingDenominator
import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_9e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAnalyticNonvanishingDenominatorStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_ef.hex_d5.Thm_GlobalTheory_ThK_Bot_DenProd_exists_hasProd_denInv
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) (T : Finset (Pl F)),
    ∃ D : ℂ → ℂ, AnalyticOnNhd ℂ D {s | 0 < s.re} ∧ ∀ s : ℂ, 0 < s.re → D s ≠ 0 ∧ HasProd (fun v : {v : Pl F // v ∉ T} => denInv E n v.1 s) (D s) := by
  first | exact @GlobalTheory.ThK.Bot.DenProd.exists_hasProd_denInv | exact GlobalTheory.ThK.Bot.DenProd.exists_hasProd_denInv | (intros; apply GlobalTheory.ThK.Bot.DenProd.exists_hasProd_denInv <;> assumption)
end _root_.GlobalTheory.T
