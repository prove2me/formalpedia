-- Prove2me | Definitions.hex_df.hex_9b.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ClozelPurity_EopV
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ClozelPurity_EopV
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:05:05.415167+00:00
-- url     : https://prove2.me/theorems/df9b7f41-8b25-5815-b21a-fc656453b138
-- title:
--   Eop V
-- statement:
--   Definitions and structural lemmas for Eop V, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/ClozelPurity/EopV.lean

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep
namespace PositivityTheory.S2.Clozel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
def EopV (π : CuspSub E a) (τ : E →+* ℂ) (i j : Fin a) : Module.End ℂ π.V :=
  (1 / 2 : ℂ) • (π.op (.lie (toL (Matrix.single i j (atEmb τ 1)))) -
    Complex.I • π.op (.lie (toL (Matrix.single i j (atEmb τ Complex.I)))))
def IsHerm (π : CuspSub E a) (B : π.V →ₗ[ℂ] π.V →ₗ⋆[ℂ] ℂ) : Prop :=
  (∀ (X : Lie E a) (φ ψ : π.V), B (π.op (.lie X) φ) ψ = -B φ (π.op (.lie X) ψ)) ∧ ∃ φ : π.V, B φ φ ≠ 0
end PositivityTheory.S2.Clozel
end


