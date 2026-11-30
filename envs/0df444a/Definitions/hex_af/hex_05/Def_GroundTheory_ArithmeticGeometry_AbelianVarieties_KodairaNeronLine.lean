-- Prove2me | Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
-- name    : GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T12:17:48.419299+00:00
-- url     : https://prove2.me/theorems/af052bfc-9fa7-5944-8564-f88a9190fb76
-- title:
--   Kodaira Neron Line
-- statement:
--   Definitions and structural lemmas for Kodaira Neron Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronLine.lean

import Mathlib
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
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
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
section Line
variable {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F}
end Line
section Counting
variable {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
end Counting
section DVR
open IsLocalRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
local notation "ι" => algebraMap 𝒪 K
section Origin
variable {π : 𝒪} (hπ : Irreducible π)
include hπ
end Origin
end DVR
end
end GroundTheory.Arith.Abelian


