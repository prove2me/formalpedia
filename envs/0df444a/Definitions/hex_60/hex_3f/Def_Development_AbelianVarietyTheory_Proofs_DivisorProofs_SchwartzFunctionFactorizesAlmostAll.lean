-- Prove2me | Definitions.hex_60.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFunctionFactorizesAlmostAll
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFunctionFactorizesAlmostAll
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T02:26:51.407914+00:00
-- url     : https://prove2.me/theorems/603f7648-366d-57c3-8c99-3085a2102572
-- title:
--   Schwartz Function Factorizes Almost All
-- statement:
--   Definitions and structural lemmas for Schwartz Function Factorizes Almost All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFunctionFactorizesAlmostAll.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_32.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupsIntegers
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
namespace GlobalTheory.SchAFactor
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
def GoodAt (v : Pl F) (Φ : (κ → AF F) → ℂ) : Prop :=
  (∀ x, Φ x ≠ 0 → ∀ i, evFin F v (x i) ∈ v.adicCompletionIntegers F) ∧
    ∀ x z, At (evFin F v) z → (∀ i, evFin F v (z i) ∈ v.adicCompletionIntegers F) → Φ (x + z) = Φ x
end GlobalTheory.SchAFactor


