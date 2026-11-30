-- Prove2me | Definitions.hex_6b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricFixedMemClosureFiniteAlgZp
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricFixedMemClosureFiniteAlgZp
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:36:49.050851+00:00
-- url     : https://prove2.me/theorems/6b731f83-46cf-57f8-9793-2b9b449988b6
-- title:
--   Geometric Fixed Mem Closure Finite Alg Zp
-- statement:
--   Definitions and structural lemmas for Geometric Fixed Mem Closure Finite Alg Zp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GeometricFixedMemClosureFiniteAlgZp.lean

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
noncomputable section
namespace GlobalTheory.K5.GeoFix
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
variable (p Ω) in

def geoField : Subfield Ω :=
  Subfield.closure (Set.range (algebraMap (O0 p) Ω) ∪ {x : Ω | IsAlgZp p x})
end GlobalTheory.K5.GeoFix


