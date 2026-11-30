-- Prove2me | Definitions.hex_75.hex_b8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeDeepQ
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BridgeDeepQ
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:44:17.959368+00:00
-- url     : https://prove2.me/theorems/75b85b16-e9f7-55f6-b77b-15d43ad7501a
-- title:
--   Bridge Deep Q
-- statement:
--   Definitions and structural lemmas for Bridge Deep Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeDeepQ.lean

import Definitions.hex_f3.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndDiamOfKnown
import Mathlib
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Definitions.hex_b0.hex_1b.Def_Formalism_FlagUnipotentLattices_HeightThresholdInequalities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeDeepQ
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates
open Formalism.HermitianLatticeCounting.S7 (P0 b1 beP)
def dqRh (X : CData) (t : ℝ) : ℝ :=
  (X.I.n : ℝ) ^ 2 * Real.sqrt (X.I.f : ℝ) * (X.g : ℝ) * X.I.rd * (2 * t) ^ ((1 : ℝ) / (X.qq : ℝ)) / 4
def sobT (X : CData) (t volK : ℝ) : ℝ :=
  (6 * beP X.I.n (P0 X.I.n X.qq X.I.f + X.I.n ^ 2 * X.I.f) X.b) ^ (X.I.n ^ 2 * X.I.f) * Real.exp (X.I.f : ℝ) *
    (17 * Real.sqrt (X.I.n : ℝ) / t ^ 2) ^ (2 * X.I.n ^ 2 * X.I.f) * X.Dc / volK
def KerDeep (X : CData) (S : CSize X) (volK : ℝ) : Prop :=
  ∀ᵐ x ∂X.μ, S.tau1 x < 1 / 2 →
    |(X.kerD x).re| ≤ sobT X (S.tau1 x) volK ∧
      (dqRh X (S.tau1 x) ≤ Real.log 2 →
        |(X.kerD x).re| ≤ (∏ P ∈ Finset.range (P0 X.I.n X.qq X.I.f),
          (2 * dqRh X (S.tau1 x) * Real.sqrt (X.I.f : ℝ) * beP X.I.n P X.b)) ^ 2 * sobT X (S.tau1 x) volK)
def VolRatioK (X : CData) (volK Cv : ℝ) : Prop :=
  0 < volK ∧ X.I.vol X.μf X.fund / volK ≤ cn_Y X ^ (Cv * (X.I.n : ℝ) ^ 2 * (X.I.f : ℝ))
def VolRatio (X : CData) (Cv : ℝ) : Prop := VolRatioK X (X.I.volKg X.μf X.g) Cv
def Comparison (X : CData) : Prop := 2 * Real.sqrt (X.I.n : ℝ) ≤ X.b ^ 2
end Formalism.MainNotions.BridgeDeepQ
end


