-- Prove2me | Definitions.hex_97.hex_25.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_SobolevContinuityLowGeneration
-- name    : Development_AbelianVarietyTheory_Counterexamples_RotationExamples_SobolevContinuityLowGeneration
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T11:41:48.287853+00:00
-- url     : https://prove2.me/theorems/9725cc10-fadb-55e9-93fa-fa1b7aff0051
-- title:
--   Sobolev Continuity Low Generation
-- statement:
--   Definitions and structural lemmas for Sobolev Continuity Low Generation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/SobolevContinuityLowGeneration.lean

import Mathlib
import Definitions.hex_47.hex_ef.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ResidueInjectivityAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
namespace GlobalTheory.Survey.SobolevContinuityLowGeneration
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
def LowGenerates (M : DSModel V S) (τ : D.what₂.Tau) : Prop :=
  ∀ ℓ : M.H τ →ₗ[ℂ] ℂ, Sobolev₂ (lieAt V τ) (M.rep τ) ℓ →
    (∀ u ∈ lowT M τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), ∀ w : M.sm τ, (w : M.H τ) = M.rep τ g u → ℓ w = 0) →
    ∀ w : M.sm τ, ℓ w = 0
end GlobalTheory.Survey.SobolevContinuityLowGeneration
end


