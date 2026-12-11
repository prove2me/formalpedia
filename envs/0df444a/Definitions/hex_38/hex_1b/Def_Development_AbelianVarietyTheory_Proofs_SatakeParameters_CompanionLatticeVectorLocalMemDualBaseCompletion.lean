-- Prove2me | Definitions.hex_38.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompanionLatticeVectorLocalMemDualBaseCompletion
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompanionLatticeVectorLocalMemDualBaseCompletion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T06:14:48.676684+00:00
-- url     : https://prove2.me/theorems/381bc8e1-f398-5fd3-a756-c259b63acb02
-- title:
--   Companion Lattice Vector Local Mem Dual Base Completion
-- statement:
--   Definitions and structural lemmas for Companion Lattice Vector Local Mem Dual Base Completion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompanionLatticeVectorLocalMemDualBaseCompletion.lean

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_64.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemLatSLatAdIff
import Definitions.hex_2e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCompletionMapsDualLattices
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV Formalism.UG Formalism.L2.PairingIndexBounds.F
open scoped TensorProduct
open Formalism.MainNotions.G.KAat Matrix
namespace GlobalTheory.CompanLocal
end GlobalTheory.CompanLocal


