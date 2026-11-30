-- Prove2me | Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:06:25.824851+00:00
-- url     : https://prove2.me/theorems/6d3e8d7a-ad0c-4cbd-b6d8-d3704c4bdc2e
-- title:
--   Unit Fundamental Lemma First Holds
-- statement:
--   Definitions and structural lemmas for Unit Fundamental Lemma First Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
namespace GlobalTheory.CompanionTheory.UnitFL
noncomputable section
section GLSide
variable {k E : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E]
def PolyIn {n : ℕ} (Γ : Matrix (Fin n) (Fin n) E) (a : GL (Fin n) E) : Prop :=
  ∃ p : E[X], (a : Matrix (Fin n) (Fin n) E) = aeval Γ p
end GLSide
end
end GlobalTheory.CompanionTheory.UnitFL


