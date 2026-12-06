-- Prove2me | Definitions.hex_cc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecayMeasurable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecayMeasurable
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:37:54.050218+00:00
-- url     : https://prove2.me/theorems/cc8c2d3e-f40c-5d75-95c5-d93b3844114d
-- title:
--   Idele Decay Measurable
-- statement:
--   Definitions and structural lemmas for Idele Decay Measurable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleDecayMeasurable.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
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
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.IdeleDecay
open scoped Classical
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def intAdeles : AddSubgroup (AF F) where
  carrier := {a | ∀ v, evFin F v a ∈ v.adicCompletionIntegers F}
  zero_mem' := fun v => by rw [map_zero]; exact zero_mem _
  add_mem' := fun ha hb v => by rw [map_add]; exact add_mem (ha v) (hb v)
  neg_mem' := fun ha v => by rw [map_neg]; exact neg_mem (ha v)
end GlobalTheory.IdeleDecay


