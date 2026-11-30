-- Prove2me | Definitions.hex_4b.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuCountOfPack
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuCountOfPack
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:32:27.033748+00:00
-- url     : https://prove2.me/theorems/4b630464-ec1c-5ae9-bbfe-2f77707744b8
-- title:
--   Cu Count Of Pack
-- statement:
--   Definitions and structural lemmas for Cu Count Of Pack, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CuCountOfPack.lean

import Definitions.hex_b3.hex_e4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReducedFacts
import Definitions.hex_4f.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndTauSLeHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
def CSize.Inv {X : CData} (S : CSize X) : Prop := ∀ γ ∈ X.I.GFset, ∀ y, S.tau1 (γ * y) = S.tau1 y
def CSize.Lip {X : CData} (S : CSize X) : Prop :=
  ∀ y g, X.φ g ≠ 0 →
    S.tau1 y * Real.exp (-(1 / (X.I.f : ℝ)) * ∑ v, cartanDistance (X.I.ε v) (g.1 v)) ≤ S.tau1 (y * g)
def CSize.LowN {X : CData} (S : CSize X) : Prop :=
  ∀ W : Submodule X.I.E (Fin X.I.n → X.I.E), X.I.IsIsot W → ∀ x, ∃ c : ℝ, 0 < c ∧ ∀ m ∈ X.I.NA W, c ≤ S.tau1 (m * x)
end Formalism.MainNotions.LeviCoordinates


