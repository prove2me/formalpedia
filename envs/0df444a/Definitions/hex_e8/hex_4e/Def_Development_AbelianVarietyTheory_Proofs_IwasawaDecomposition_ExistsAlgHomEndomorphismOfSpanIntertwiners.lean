-- Prove2me | Definitions.hex_e8.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAlgHomEndomorphismOfSpanIntertwiners
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAlgHomEndomorphismOfSpanIntertwiners
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T09:29:09.172748+00:00
-- url     : https://prove2.me/theorems/e84ec0f8-cb2c-51c1-908f-d75552e127f7
-- title:
--   Exists Alg Hom Endomorphism Of Span Intertwiners
-- statement:
--   Definitions and structural lemmas for Exists Alg Hom Endomorphism Of Span Intertwiners, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAlgHomEndomorphismOfSpanIntertwiners.lean

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_48.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SpanRangeEqTopOfIsIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
namespace GlobalTheory.FinPart
open scoped MonoidAlgebra
end GlobalTheory.FinPart


