-- Prove2me | Definitions.hex_8e.hex_62.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplit
-- name    : GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:28:35.606597+00:00
-- url     : https://prove2.me/theorems/8e621a1d-9871-5e9b-8d48-4941b772a6e0
-- title:
--   Kodaira Neron Split
-- statement:
--   Definitions and structural lemmas for Kodaira Neron Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplit.lean

import Mathlib
import Definitions.hex_dc.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronTate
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
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing IsDiscreteValuationRing Polynomial
noncomputable section
section Node
variable {F : Type*} [Field F] (V : WeierstrassCurve F)
end Node
section Form
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪] [DecidableEq (ResidueField 𝒪)] {π : 𝒪}
  (hπ : Irreducible π) (W : WeierstrassCurve 𝒪)
include hπ
end Form
section Main
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic]
local notation "ι" => algebraMap 𝒪 K
local notation "v" => addVal 𝒪
end Main
end
end GroundTheory.Arith.Abelian


