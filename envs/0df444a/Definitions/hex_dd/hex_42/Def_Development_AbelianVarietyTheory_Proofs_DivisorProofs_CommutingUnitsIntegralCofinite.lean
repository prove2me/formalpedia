-- Prove2me | Definitions.hex_dd.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingUnitsIntegralCofinite
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingUnitsIntegralCofinite
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:47:31.787235+00:00
-- url     : https://prove2.me/theorems/dd42fc45-da42-5ad5-b401-aeb8576a90d8
-- title:
--   Commuting Units Integral Cofinite
-- statement:
--   Definitions and structural lemmas for Commuting Units Integral Cofinite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutingUnitsIntegralCofinite.lean

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordL
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntCZero
import Definitions.hex_a6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFixedFieldEmbeddingInjective
import Definitions.hex_7f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMonicPolynomialOfUnitRelation
import Definitions.hex_40.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIsIntegralOfIntegralCoordsLocalTensorStatement
import Definitions.hex_6b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralCoordsScalarTensorInclusionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.AwayOrb GlobalTheory.FinClsLoc
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.LocNormTau
variable {p : ℕ} [Fact p.Prime]
def tauR (G : HTGroup p) (β : G.Cˣ) (R : Type) [CommRing R] [Algebra ℚ R] (x : R ⊗[ℚ] G.C) : R ⊗[ℚ] G.C :=
  inC G R (β : G.C) * (starT G.star R x).unop * inC G R ((β⁻¹ : G.Cˣ) : G.C)
variable (G : HTGroup p) (β : G.Cˣ) (R : Type) [CommRing R] [Algebra ℚ R]
end GlobalTheory.LocNormTau
namespace GlobalTheory.LocNormTau
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.LocNormTau


