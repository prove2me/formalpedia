-- Prove2me | Definitions.hex_44.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactConjTwistedCentralizer
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactConjTwistedCentralizer
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T18:38:54.521456+00:00
-- url     : https://prove2.me/theorems/44f0e44e-ff07-5c02-9ea7-a46257a651c5
-- title:
--   Compact Conj Twisted Centralizer
-- statement:
--   Definitions and structural lemmas for Compact Conj Twisted Centralizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactConjTwistedCentralizer.lean

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_12.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralFiberDecompositionInvariantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
noncomputable section
namespace GlobalTheory.CompanionTheory.LocVan.TNorm
variable {n : ℕ}
def zSet (T : Subgroup (GL (Fin n) ℂ)) (W₁ W₂ : Submodule ℂ (Fin n → ℂ))
    (U : Set (GL (Fin n) ℂ)) : Set (GL (Fin n) ℂ) :=
  {g | ∃ t ∈ T, ∃ X : nilrad W₁ W₂, ∃ c ∈ U, t * uOf X * c = g}
end GlobalTheory.CompanionTheory.LocVan.TNorm
namespace GlobalTheory.CompanionTheory.LocVan
end GlobalTheory.CompanionTheory.LocVan
end


