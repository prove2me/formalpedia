-- Prove2me | Definitions.hex_58.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastKernelFiniteDatumBoundedLevelSize
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastKernelFiniteDatumBoundedLevelSize
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:32:08.766004+00:00
-- url     : https://prove2.me/theorems/58a67682-3007-5f8a-9d5a-fadd668e4fef
-- title:
--   Last Kernel Finite Datum Bounded Level Size
-- statement:
--   Definitions and structural lemmas for Last Kernel Finite Datum Bounded Level Size, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LastKernelFiniteDatumBoundedLevelSize.lean

import Mathlib
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColHeightSharpWith
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_ef.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantEighth
import Definitions.hex_08.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BadPrimesSharp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Core.Ht2.LastDatumS
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms GlobalTheory.CoreHt GlobalTheory.Core.Ht2
open scoped ComplexOrder
open GlobalTheory.TopStep GlobalTheory.ColNorms.LastDatum
end GlobalTheory.Core.Ht2.LastDatumS


