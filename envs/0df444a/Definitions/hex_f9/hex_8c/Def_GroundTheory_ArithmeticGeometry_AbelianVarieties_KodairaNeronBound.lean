-- Prove2me | Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
-- name    : GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T12:24:23.372263+00:00
-- url     : https://prove2.me/theorems/f98ca0eb-4f44-5e9a-99b4-3919c4724083
-- title:
--   Kodaira Neron Bound
-- statement:
--   Definitions and structural lemmas for Kodaira Neron Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronBound.lean

import Mathlib
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
section Roots
variable {k : Type*} [Field k] [DecidableEq k]
def quadRoots (a b c : k) : Finset k := (C a * X ^ 2 + C b * X + C c).roots.toFinset
def cubicRoots (a b c d : k) : Finset k := (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).roots.toFinset
end Roots
section Algebra
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] (W : WeierstrassCurve 𝒪) {π : 𝒪}
  (hπ : Irreducible π)
include hπ
end Algebra
section Bound
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
def KNBound (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] (n : ℕ) : Prop :=
  Finite ((curveK K W).Point ⧸ E0 K W) ∧ Nat.card ((curveK K W).Point ⧸ E0 K W) ≤ n
variable (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic]
local notation "ι" => algebraMap 𝒪 K
variable {π : 𝒪} (hπ : Irreducible π)
include hπ
end Bound
end
end GroundTheory.Arith.Abelian


