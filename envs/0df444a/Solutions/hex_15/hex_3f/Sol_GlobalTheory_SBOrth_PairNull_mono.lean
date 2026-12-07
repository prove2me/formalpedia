-- Prove2me | solution 1 for GlobalTheory.SBOrth.PairNull.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:47:45.137148+00:00
-- url     : https://prove2.me/submissions/48d7fb98-46bb-4f93-b727-ced8a583ac94

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_b7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyConstantCharactersSeparate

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
open GlobalTheory GlobalTheory.SBOrth
open Set Function
variable {Z : Type} [TopologicalSpace Z]
namespace GlobalTheory.SBOrth
namespace PairNull
theorem _root_.solution {β : (Z → ℂ) → (Z → ℂ) → ℂ} {U V U' V' : Set Z} (h : PairNull β U V)
    (hU : U' ⊆ U) (hV : V' ⊆ V) : PairNull β U' V' := by
  intro f' hf' g' hg' h1 h2
  exact h f' hf' g' hg' (fun z hz => h1 z (fun h => hz (hU h))) (fun z hz => h2 z (fun h => hz (hV h)))
end PairNull
end GlobalTheory.SBOrth
