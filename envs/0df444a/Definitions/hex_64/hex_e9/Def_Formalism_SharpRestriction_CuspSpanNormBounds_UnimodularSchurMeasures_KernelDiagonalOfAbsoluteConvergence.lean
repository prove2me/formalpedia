-- Prove2me | Definitions.hex_64.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfAbsoluteConvergence
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfAbsoluteConvergence
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:22:38.635227+00:00
-- url     : https://prove2.me/theorems/64e98f1b-6426-41bf-9a0b-f6d9ab4ba1b5
-- title:
--   Kernel Diagonal Of Absolute Convergence
-- statement:
--   Definitions and structural lemmas for Kernel Diagonal Of Absolute Convergence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/KernelDiagonalOfAbsoluteConvergence.lean

import Definitions.hex_bf.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfL2UnfoldIdempotent
import Definitions.hex_3e.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrkaMeasKabRight
import Definitions.hex_05.hex_53.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrkbLeOneAddSq
import Definitions.hex_18.hex_ad.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrkpCoefCont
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
open MeasureTheory NumberField Set TopologicalSpace
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
def AbsKernelSquareIntegrable (X : CData) : Prop :=
  ∀ᵐ x ∂X.μ, ∫⁻ y, (∑' γ : X.I.GFset, ‖X.φ (x⁻¹ * (γ : X.I.GA) * y)‖ₑ) ^ 2 ∂X.μ ≠ ∞
def PhiIdem (X : CData) : Prop :=
  Measurable X.φ ∧ (∀ z, X.φ z⁻¹ = star (X.φ z)) ∧ ∀ z, ∫ g, X.φ g * X.φ (g⁻¹ * z) ∂(X.I.muA X.μf) = X.φ z
end Formalism.MainNotions.LeviCoordinates
end


