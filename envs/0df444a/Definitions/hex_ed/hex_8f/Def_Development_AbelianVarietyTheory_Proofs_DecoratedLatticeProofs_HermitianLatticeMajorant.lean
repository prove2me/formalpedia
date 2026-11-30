-- Prove2me | Definitions.hex_ed.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLatticeMajorant
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLatticeMajorant
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:49:01.014663+00:00
-- url     : https://prove2.me/theorems/ed8f8156-3424-59b5-8e21-7a389e06c1cc
-- title:
--   Hermitian Lattice Majorant
-- statement:
--   Definitions and structural lemmas for Hermitian Lattice Majorant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HermitianLatticeMajorant.lean

import Mathlib
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_36.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianSelfDualMaxSlopeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues
open scoped Matrix ComplexOrder
namespace GlobalTheory.SelfDualSlope
open Formalism.L2.GlobalTheoryTheory.HLatOps
end GlobalTheory.SelfDualSlope


