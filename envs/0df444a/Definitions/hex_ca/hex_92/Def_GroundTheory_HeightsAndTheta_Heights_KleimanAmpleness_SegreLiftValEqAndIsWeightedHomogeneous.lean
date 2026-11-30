-- Prove2me | Definitions.hex_ca.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftValEqAndIsWeightedHomogeneous
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftValEqAndIsWeightedHomogeneous
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T23:57:49.003827+00:00
-- url     : https://prove2.me/theorems/ca9260ca-99b0-58ce-813b-7ab989ff990e
-- title:
--   Segre Lift Val Eq And Is Weighted Homogeneous
-- statement:
--   Definitions and structural lemmas for Segre Lift Val Eq And Is Weighted Homogeneous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SegreLiftValEqAndIsWeightedHomogeneous.lean

import Mathlib
import Definitions.hex_57.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiProjPrime blockWeight)
noncomputable section
section Lift
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {F : Type} [Field F]
def segreSubstVal : (Σ d, segreIdx ι d) → MRing ι F
  | ⟨Sum.inl _, c⟩ => ∏ k, X ⟨k, c k⟩
  | ⟨Sum.inr k, i⟩ => X ⟨k, i⟩
def segreDeg (b : Unit ⊕ K → ℕ) : K → ℕ := fun k => b (Sum.inr k) + b (Sum.inl ())
end Lift
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


