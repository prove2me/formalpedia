-- Prove2me | Definitions.hex_c8.hex_e5.Def_Formalism_PeriodIntegrals_RepsIndep
-- name    : Formalism_PeriodIntegrals_RepsIndep
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:22:39.426204+00:00
-- url     : https://prove2.me/theorems/c8e57c5e-07eb-5141-8f27-da70cc0e5854
-- title:
--   Reps Indep
-- statement:
--   Definitions and structural lemmas for Reps Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/RepsIndep.lean

import Mathlib
import Definitions.hex_2e.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeMainT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.RepsIndep
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.UniformConstantsAndStatements NumberField
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def StepFix (D : D7) : Prop :=
  ∀ {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V),
    IsRowLat D F0 Λ → IsRowLat D F0 Λ' →
    ∀ γ ∈ stabF D F0, Formalism.HermitianLatticesTheory.gmap γ Λ' = Λ →
      ∃ γ₀ ∈ stabF D F0, (∀ a, γ₀ (F0.e a) = F0.e a) ∧ Formalism.HermitianLatticesTheory.gmap γ₀ Λ' = Λ
def StepCnt (D : D7) : Prop :=
  ∀ {T : D.host.E} (T' : D.host.E) (F0 : FlagG (VS D) D.R.rS T) (Λ : Submodule (𝓞 D.host.E) (VS D).V),
    IsRowLat D F0 Λ →
    ∀ γ₀ ∈ stabF D F0, (∀ a, γ₀ (F0.e a) = F0.e a) →
      ∀ Z : Cnt.GramM D, cntZ D T' (Formalism.HermitianLatticesTheory.gmap γ₀ Λ) (lf D F0) Z = cntZ D T' Λ (lf D F0) Z
def Assembly : Prop :=
  ∀ D : D7, StepFix D → StepCnt D → ∀ u u' : D.what₂.Word, Formalism.MainNotions.S.MainBoundWithDegrees.NuTotIndep D u u'
end PI.RepsIndep


