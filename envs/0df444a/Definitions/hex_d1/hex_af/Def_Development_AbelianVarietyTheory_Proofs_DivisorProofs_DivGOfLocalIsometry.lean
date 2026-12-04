-- Prove2me | Definitions.hex_d1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivGOfLocalIsometry
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivGOfLocalIsometry
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T15:24:16.371502+00:00
-- url     : https://prove2.me/theorems/d1af5e80-f9cc-507c-a12d-b97fe58cabf2
-- title:
--   Div GOf Local Isometry
-- statement:
--   Definitions and structural lemmas for Div GOf Local Isometry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivGOfLocalIsometry.lean

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_08.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicUnitarySupportedAtFinitePlaceEqLocalUnitar
import Definitions.hex_bb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalMatrixDoubleCosetOfElementaryDivisors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField GlobalTheory.PlaceComp
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.DivTransport
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
noncomputable def evVec {n : Type} (v : HeightOneSpectrum (𝓞 F)) (x : n → Af F ⊗[F] E) : n → Fv F v ⊗[F] E :=
  fun i => evF E v (x i)
end GlobalTheory.DivTransport


