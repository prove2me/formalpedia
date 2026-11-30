-- Prove2me | Definitions.hex_12.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfWeight
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfWeight
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:36:10.802007+00:00
-- url     : https://prove2.me/theorems/12e85de6-f164-52b2-b892-d7fed85850c5
-- title:
--   Exists Ne Zero Of Weight
-- statement:
--   Definitions and structural lemmas for Exists Ne Zero Of Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean

import Mathlib
import Definitions.hex_a3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailExtra
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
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
open MvPolynomial Filter
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
noncomputable section
namespace SegreNum
section Values
variable {F : Type} [Field F] {K : Type} [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
  [Algebra F Ω]
def vals (F : Type) [Field F] [Algebra F Ω] (y : (Σ k, ι k) → Ω) (d : K → ℕ) : Submodule F Ω :=
  (weightedHomogeneousSubmodule F (NumbersDVR.blockWeight ι) d).map (aeval y).toLinearMap
end Values
section Eventual
variable {K : Type}
def shiftDeg (D : Unit ⊕ K → ℤ) : K → ℤ := fun k => D (Sum.inr k) + D (Sum.inl ())
end Eventual
section Segre
variable {F : Type} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
  [Algebra F Ω]
end Segre
end SegreNum
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


