-- Prove2me | Definitions.hex_b7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyConstantCharactersSeparate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyConstantCharactersSeparate
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:22:04.241413+00:00
-- url     : https://prove2.me/theorems/b7e24072-1b72-576d-86f0-2bb4ce6ee535
-- title:
--   Locally Constant Characters Separate
-- statement:
--   Definitions and structural lemmas for Locally Constant Characters Separate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyConstantCharactersSeparate.lean

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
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
namespace GlobalTheory.SBOrth
open Set Function
variable {Z : Type} [TopologicalSpace Z]
def PairNull (β : (Z → ℂ) → (Z → ℂ) → ℂ) (U V : Set Z) : Prop :=
  ∀ f' ∈ SB Z, ∀ g' ∈ SB Z, (∀ z ∉ U, f' z = 0) → (∀ z ∉ V, g' z = 0) → β f' g' = 0
end GlobalTheory.SBOrth
open Set Function


