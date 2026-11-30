-- Prove2me | Definitions.hex_00.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyDoubleCosetBesselBoundOfGap
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_FamilyDoubleCosetBesselBoundOfGap
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:57:54.155258+00:00
-- url     : https://prove2.me/theorems/001a2976-8129-5cef-9f6f-e6eebf7d00eb
-- title:
--   Family Double Coset Bessel Bound Of Gap
-- statement:
--   Definitions and structural lemmas for Family Double Coset Bessel Bound Of Gap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FamilyDoubleCosetBesselBoundOfGap.lean

import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
set_option linter.unusedVariables false
namespace Formalism.MainNotions.BridgeCS3d
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BridgeLemma₄
def GapNearParameters (Cg0 : ℝ) : Prop :=
  ∀ (D : D7) (Ch Cg Cq : ℝ), Cg0 ≤ Cg → 1 ≤ Cq → ∀ (L : LocBessel D.R.k D.R.rS) (lam0 μ : Fin (2 * D.R.rS + D.R.k + 1) → ℝ)
    (ka b κ : ℝ), NearbyChamberParameters D Ch Cg Cq L lam0 μ ka b κ →
    ∃ h : ℝ, Formalism.QuantumDeterminants.GapAtLeast L.ε μ h ∧ Formalism.FourierDecayAlt.ThreeDimData.GapOK D.R.k D.R.rS h
section Family
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
end Family
end Formalism.MainNotions.BridgeCS3d


