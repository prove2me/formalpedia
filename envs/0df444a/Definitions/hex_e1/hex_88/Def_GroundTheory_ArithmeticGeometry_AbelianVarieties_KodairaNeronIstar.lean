-- Prove2me | Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar
-- name    : GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T12:41:39.001135+00:00
-- url     : https://prove2.me/theorems/e188d003-9952-5651-9f6a-08d60a62fa3e
-- title:
--   Kodaira Neron Istar
-- statement:
--   Definitions and structural lemmas for Kodaira Neron Istar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronIstar.lean

import Mathlib
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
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
def StageY {𝒪 : Type*} [CommRing 𝒪] (π : 𝒪) (j : ℕ) (W : WeierstrassCurve 𝒪) : Prop :=
  π ∣ W.a₁ ∧ (∃ A₂, W.a₂ = π * A₂ ∧ ¬π ∣ A₂) ∧ π ^ j ∣ W.a₃ ∧ π ^ (j + 1) ∣ W.a₄ ∧
    π ^ (2 * j) ∣ W.a₆
def StageX {𝒪 : Type*} [CommRing 𝒪] (π : 𝒪) (j : ℕ) (W : WeierstrassCurve 𝒪) : Prop :=
  π ∣ W.a₁ ∧ (∃ A₂, W.a₂ = π * A₂ ∧ ¬π ∣ A₂) ∧ π ^ (j + 1) ∣ W.a₃ ∧ π ^ (j + 1) ∣ W.a₄ ∧
    π ^ (2 * j + 1) ∣ W.a₆
section Algebra
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (W : WeierstrassCurve 𝒪) {π : 𝒪} (hπ : Irreducible π)
include hπ
end Algebra
section Bound
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] {π : 𝒪} (hπ : Irreducible π)
include hπ
local notation "ι" => algebraMap 𝒪 K
end Bound
end
end GroundTheory.Arith.Abelian


