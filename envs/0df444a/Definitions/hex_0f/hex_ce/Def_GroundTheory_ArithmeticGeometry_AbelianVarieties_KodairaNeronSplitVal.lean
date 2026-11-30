-- Prove2me | Definitions.hex_0f.hex_ce.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplitVal
-- name    : GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplitVal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T13:00:20.934576+00:00
-- url     : https://prove2.me/theorems/0fce5ddb-6d56-5483-bbce-c539963a5161
-- title:
--   Kodaira Neron Split Val
-- statement:
--   Definitions and structural lemmas for Kodaira Neron Split Val, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean

import Mathlib
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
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
noncomputable section
open IsDiscreteValuationRing
def iotaN (n : ℕ) (a b : ℕ∞) : ZMod n :=
  if b ≤ a then ((b.toNat : ℕ) : ZMod n) else -((a.toNat : ℕ) : ZMod n)
section Val
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] {π : 𝒪}
  (hπ : Irreducible π)
local notation "v" => addVal 𝒪
variable {e q : 𝒪}
end Val
section Alg
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] {π : 𝒪}
  (hπ : Irreducible π)
local notation "v" => addVal 𝒪
variable {e q : 𝒪}
end Alg
end
end GroundTheory.Arith.Abelian


