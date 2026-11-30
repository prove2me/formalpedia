-- Prove2me | Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
-- name    : Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:17:04.967761+00:00
-- url     : https://prove2.me/theorems/8115a4f4-a1cb-5338-931e-bb3eb2e0ecbc
-- title:
--   Separable Form Group Element Fixes Unique Positive Line
-- statement:
--   Definitions and structural lemmas for Separable Form Group Element Fixes Unique Positive Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/SeparableFormGroupElementFixesUniquePositiveLine.lean

import Mathlib
import Definitions.hex_03.hex_59.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFFCurve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Conj
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar.Top
def RootLineDeRhamModel : Prop :=
  ∀ (Ψ : Type) [Fintype Ψ] (N : ℕ) (M : RootModel Ψ N) (j p : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
    (H : Host E) (_ : DRTie M j p H), p.Prime → 2 < p → 1 ≤ j → j < N →
    ∀ mu : Wt Ψ N, Dominant mu → NefThreshold j p mu → M.NefAt p mu 0
end GlobalTheory.CompanionTheory.Ar.Conj


