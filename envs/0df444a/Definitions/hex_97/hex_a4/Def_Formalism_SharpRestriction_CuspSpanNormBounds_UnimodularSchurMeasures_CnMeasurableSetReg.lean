-- Prove2me | Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:44:13.166541+00:00
-- url     : https://prove2.me/theorems/97a4abc0-c00f-43ca-91eb-92a63186f44f
-- title:
--   Cn Measurable Set Reg
-- statement:
--   Definitions and structural lemmas for Cn Measurable Set Reg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurableSetReg.lean

import Definitions.hex_de.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnDensNonneg
import Definitions.hex_ed.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnKappaBoundAbs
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
def cn_wt {a : ℕ} (j : Fin a → ℕ) (f : ℕ) (t : Fin a → ℝ) : ℝ := ∏ x, (2 * (f : ℝ) * j x / t x)
namespace CSize
variable {X : CData} (S : CSize X)
def Density : Prop :=
  ∀ (J : ℕ) (c : Composition J), 1 ≤ J → J ≤ X.qq → ∀ Ψ : (Fin c.length → ℝ) → ℝ≥0∞, Measurable Ψ →
    ∫⁻ x in S.str J c, Ψ (S.tau J c x) ∂X.μ ≤
      ENNReal.ofReal (X.I.vol X.μf X.fund * S.kap J c) *
        ∫⁻ t in cn_Reg c.length, Ψ t * ENNReal.ofReal
          (cn_dens c.blocksFun (X.I.n - 2 * J) X.I.f t * cn_wt c.blocksFun X.I.f t)
def NearCount (εN δ : ℝ) : Prop :=
  (∀ x ∈ S.I0, ∀ γ : X.I.GFset, γ ≠ X.one' → (∀ v, X.dist x γ v ≤ εN) → X.φ (x⁻¹ * (γ : X.I.GA) * x) = 0) ∧
    ∀ (J : ℕ) (c : Composition J), ∀ x ∈ S.str J c, ∀ T : Finset X.I.GFset,
      (∀ γ ∈ T, (γ ≠ X.one' ∧ ∀ v, X.dist x γ v ≤ εN) ∧ X.φ (x⁻¹ * (γ : X.I.GA) * x) ≠ 0) →
      (T.card : ℝ) ≤ cn_cnt c.blocksFun (X.I.n - 2 * J) X.I.f δ (S.tau J c x)
end CSize
end Formalism.MainNotions.LeviCoordinates
end


