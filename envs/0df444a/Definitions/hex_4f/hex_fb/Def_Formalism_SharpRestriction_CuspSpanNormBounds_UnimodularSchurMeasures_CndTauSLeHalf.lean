-- Prove2me | Definitions.hex_4f.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndTauSLeHalf
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndTauSLeHalf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T06:53:35.820048+00:00
-- url     : https://prove2.me/theorems/4ffbc4b9-32b7-4d34-a0f8-136ba6b5d6b4
-- title:
--   Cnd Tau SLe Half
-- statement:
--   Definitions and structural lemmas for Cnd Tau SLe Half, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CndTauSLeHalf.lean

import Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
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
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
def CSize.PackCount {X : CData} (S : CSize X) : Prop :=
  ∀ x : X.I.GA, ∀ r : InfinitePlace X.I.F → ℝ, (∀ v, 0 ≤ r v) → ∀ T : Finset X.I.GFset,
    (∀ γ ∈ T, X.φ (x⁻¹ * (γ : X.I.GA) * x) ≠ 0 ∧ ∀ v, X.dist x γ v ≤ r v) →
    (T.card : ℝ) ≤
      (1 + 2 * (∏ v, Real.sqrt (X.I.n : ℝ) * Real.exp (r v)) ^ (1 / (Fintype.card (InfinitePlace X.I.F) : ℝ)) /
        S.tau1 x ^ 2) ^ (2 * X.I.n ^ 2 * Fintype.card (InfinitePlace X.I.F))
structure CDeep (X : CData) where
  theta : X.I.GA → ℝ
  rho : X.I.GA → ℝ
  Bs : X.I.GA → ℝ
  volK : ℝ
def CSize.DeepStepsY {X : CData} (S : CSize X) (T : CDeep X) (Cd : ℝ) : Prop :=
  0 < T.volK ∧ X.I.vol X.μf X.fund / T.volK ≤ cn_Y X ^ (Cd * (X.I.n : ℝ) ^ 2 * (X.I.f : ℝ)) ∧
    ∀ᵐ x ∂X.μ, S.tau1 x < 1 / 2 →
      0 ≤ T.theta x ∧ T.theta x ≤ cn_Y X ^ Cd * (2 * S.tau1 x) ^ (1 / (X.qq : ℝ)) ∧
      |(X.kerD x).re| ≤ T.theta x ^ (2 * Formalism.HermitianLatticeCounting.S7.P0 X.I.n X.qq X.I.f) * T.Bs x ∧
      T.Bs x ≤ cn_Y X ^ (Cd * (X.I.n : ℝ) ^ 2 * (X.I.f : ℝ)) * (1 / S.tau1 x) ^ (4 * X.I.n ^ 2 * X.I.f) * X.Dc / T.volK
def CSize.DeepStepsV {X : CData} (S : CSize X) (T : CDeep X) (Cd : ℝ) : Prop :=
  0 < T.volK ∧ X.I.vol X.μf X.fund / T.volK ≤ cn_Y X ^ (Cd * (X.I.n : ℝ) ^ 2 * (X.I.f : ℝ)) ∧
    ∀ᵐ x ∂X.μ, S.tau1 x < 1 / 2 →
      0 ≤ T.rho x ∧
      T.rho x ≤ Cd * (X.I.n : ℝ) ^ 2 * (X.I.f : ℝ) * (X.g : ℝ) * X.I.rd * (2 * S.tau1 x) ^ (1 / (X.qq : ℝ)) ∧
      |(X.kerD x).re| ≤ (Cd * T.rho x * (X.I.n : ℝ) ^ 2 * (X.I.f : ℝ) * Formalism.HermitianLatticeCounting.S7.b1 X.I.n X.qq X.I.f X.b) ^
          (2 * Formalism.HermitianLatticeCounting.S7.P0 X.I.n X.qq X.I.f) * T.Bs x ∧
      T.Bs x ≤ X.Dc * T.volK⁻¹ * (Cd * (X.I.n : ℝ) ^ 2 * Formalism.HermitianLatticeCounting.S7.b1 X.I.n X.qq X.I.f X.b) ^ (X.I.n ^ 2 * X.I.f) *
          (Cd / S.tau1 x) ^ (4 * X.I.n ^ 2 * X.I.f)
end Formalism.MainNotions.LeviCoordinates
end


