-- Prove2me | Definitions.hex_19.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraceFiniteEtaleGaloisCoverLadic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraceFiniteEtaleGaloisCoverLadic
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:53:30.335344+00:00
-- url     : https://prove2.me/theorems/196ffe39-17d0-5393-8480-7af6a1df8662
-- title:
--   Exists Trace Finite Etale Galois Cover Ladic
-- statement:
--   Definitions and structural lemmas for Exists Trace Finite Etale Galois Cover Ladic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTraceFiniteEtaleGaloisCoverLadic.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_06.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Divisors_E5
import Definitions.hex_b6.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraceOfFiniteEtaleDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace GlobalTheory.EtC.TrGal
open GlobalTheory.EtC.Tr GlobalTheory.EtC.TrDeg
variable (R : Type) [CommRing R]
end GlobalTheory.EtC.TrGal
end


