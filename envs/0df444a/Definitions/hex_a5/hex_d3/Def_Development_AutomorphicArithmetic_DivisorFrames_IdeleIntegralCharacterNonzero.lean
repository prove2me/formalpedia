-- Prove2me | Definitions.hex_a5.hex_d3.Def_Development_AutomorphicArithmetic_DivisorFrames_IdeleIntegralCharacterNonzero
-- name    : Development_AutomorphicArithmetic_DivisorFrames_IdeleIntegralCharacterNonzero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T21:27:56.088671+00:00
-- url     : https://prove2.me/theorems/a5d32901-097c-5030-9558-252407d0fe26
-- title:
--   Idele Integral Character Nonzero
-- statement:
--   Definitions and structural lemmas for Idele Integral Character Nonzero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/IdeleIntegralCharacterNonzero.lean

import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBDefs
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open scoped Classical
section
open GlobalTheory.ArchIdeleDecay MeasureTheory.Measure
attribute [local instance] secondCountable_unitsC borel_unitsC
noncomputable def UpperTheory.unitsIntegrand {ι : Type} [Fintype ι] (κ : ι → ℤ) (e : ℕ) (Φ : (ι → ℂ) → ℂ)
    (a : ι → ℂˣ) : ℂ :=
  ((∏ w, ((a w : ℂ) / (‖(a w : ℂ)‖ : ℂ)) ^ κ w) * ((∏ w, ‖(a w : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (e + 1)) *
    Φ (fun w => (a w : ℂ))
end


