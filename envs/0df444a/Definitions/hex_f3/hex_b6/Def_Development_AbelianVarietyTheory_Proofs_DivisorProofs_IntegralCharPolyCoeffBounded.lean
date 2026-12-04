-- Prove2me | Definitions.hex_f3.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCharPolyCoeffBounded
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCharPolyCoeffBounded
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T10:33:40.532693+00:00
-- url     : https://prove2.me/theorems/f3b6710b-0d37-569c-babe-84455044946f
-- title:
--   Integral Char Poly Coeff Bounded
-- statement:
--   Definitions and structural lemmas for Integral Char Poly Coeff Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCharPolyCoeffBounded.lean

import Definitions.hex_d3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeLevelFamilyIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open scoped Classical TensorProduct
open GlobalTheory.BCT
namespace GlobalTheory.BCT.GeoFin
end GlobalTheory.BCT.GeoFin


