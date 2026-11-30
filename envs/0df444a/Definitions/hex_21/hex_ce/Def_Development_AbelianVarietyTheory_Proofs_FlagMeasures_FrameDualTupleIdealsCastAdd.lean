-- Prove2me | Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T07:16:43.970259+00:00
-- url     : https://prove2.me/theorems/21ceb271-edc3-45f9-b75f-e24e2fd2eef4
-- title:
--   Frame Dual Tuple Ideals Cast Add
-- statement:
--   Definitions and structural lemmas for Frame Dual Tuple Ideals Cast Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameDualTupleIdealsCastAdd.lean

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass
open scoped TensorProduct ENNReal nonZeroDivisors
namespace GlobalTheory.SnMass.FrameDual
section Det
variable {A : Type} [CommRing A]
end Det
section Ideals
variable {E : Type} [Field E] [NumberField E]
def Stab (σ : E →+* E) (I : FractionalIdeal (𝓞 E)⁰ E) : Prop := ∀ x ∈ I, σ x ∈ I
end Ideals
section Frame
variable {E : Type} [Field E] [NumberField E]
variable {F : Type} [Field F] [NumberField F] [Algebra F E]
end Frame
end GlobalTheory.SnMass.FrameDual


