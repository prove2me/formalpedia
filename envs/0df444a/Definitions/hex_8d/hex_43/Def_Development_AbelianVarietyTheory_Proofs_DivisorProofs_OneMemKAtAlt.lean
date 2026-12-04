-- Prove2me | Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:01:22.898092+00:00
-- url     : https://prove2.me/theorems/8d43a0b1-c5a4-50f9-8516-18b456204536
-- title:
--   One Mem KAt Alt
-- statement:
--   Definitions and structural lemmas for One Mem KAt Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneMemKAtAlt.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndLine
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def KAt (σ : E →ₐ[F] E) {d : ℕ} (W : Spc F E d) (v : Pl F) : Set (UA σ W.J) :=
  {k | k ∈ UAt σ W (evFin F v) ∧ ∀ z ∈ latHat W, mat k *ᵥ z ∈ latHat W ∧ mat k⁻¹ *ᵥ z ∈ latHat W}
end GlobalTheory.IndLine


