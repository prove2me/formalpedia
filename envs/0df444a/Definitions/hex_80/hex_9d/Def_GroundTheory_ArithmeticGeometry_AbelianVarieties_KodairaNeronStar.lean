-- Prove2me | Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
-- name    : GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T12:34:54.373334+00:00
-- url     : https://prove2.me/theorems/809df01c-5345-4339-907c-59c51fa15a85
-- title:
--   Kodaira Neron Star
-- statement:
--   Definitions and structural lemmas for Kodaira Neron Star, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronStar.lean

import Mathlib
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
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
def Scalable {𝒪 : Type*} [CommRing 𝒪] (π : 𝒪) (W : WeierstrassCurve 𝒪) : Prop :=
  π ∣ W.a₁ ∧ π ^ 2 ∣ W.a₂ ∧ π ^ 3 ∣ W.a₃ ∧ π ^ 4 ∣ W.a₄ ∧ π ^ 6 ∣ W.a₆
section Algebra
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] (W : WeierstrassCurve 𝒪) {π : 𝒪}
  (hπ : Irreducible π)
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


