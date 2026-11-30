-- Prove2me | Definitions.hex_5a.hex_72.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwFieldZPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafTwFieldZPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:48:45.48023+00:00
-- url     : https://prove2.me/theorems/5a7226dd-c913-54d3-9177-df6408c03560
-- title:
--   Leaf Tw Field ZPf
-- statement:
--   Definitions and structural lemmas for Leaf Tw Field ZPf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwFieldZPf.lean

import Definitions.hex_5d.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecKillCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.E.E8.TwSec.FieldZ
variable {q : ℕ} [NeZero q] {K : Type} [CommRing K] [IsDomain K]
open Classical in

def ex (j : ℤ) (ζ : Prim q K) (ξ : Prim q K) : ZMod q :=
  if h : ∃ u : (ZMod q)ˣ, ξ.1 = ζ.1 ^ (u : ZMod q).val then (((h.choose) ^ j : (ZMod q)ˣ) : ZMod q) else 0
def Φ (j : ℤ) (ζ : Prim q K) : (Prim q K →₀ ULift.{1} (ZMod q)) →ₗ[ULift.{1} (ZMod q)] ULift.{1} (ZMod q) :=
  Finsupp.linearCombination (ULift.{1} (ZMod q)) (fun ξ => ULift.up (ex j ζ ξ))
end FieldZ
end LateralTheory.E.E8.TwSec


