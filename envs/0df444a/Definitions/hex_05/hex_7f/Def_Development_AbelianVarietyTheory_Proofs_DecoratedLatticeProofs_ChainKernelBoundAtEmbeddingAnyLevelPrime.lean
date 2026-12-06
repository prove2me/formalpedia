-- Prove2me | Definitions.hex_05.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainKernelBoundAtEmbeddingAnyLevelPrime
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainKernelBoundAtEmbeddingAnyLevelPrime
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T20:13:05.776221+00:00
-- url     : https://prove2.me/theorems/057fcf52-9e22-5dab-ad44-45b2993dcf61
-- title:
--   Chain Kernel Bound At Embedding Any Level Prime
-- statement:
--   Definitions and structural lemmas for Chain Kernel Bound At Embedding Any Level Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ChainKernelBoundAtEmbeddingAnyLevelPrime.lean

import Mathlib
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColHeightSharpWith
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_20.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnNormsOf
import Definitions.hex_08.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BadPrimesSharp
import Definitions.hex_73.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeightsRows
import Definitions.hex_b8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormMuInvDetZeroOrOne
import Definitions.hex_8b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SharpUnitAtBadPrimesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms GlobalTheory.CoreHt GlobalTheory.Core.Ht2
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.Core.Ht2.KernelS
end GlobalTheory.Core.Ht2.KernelS


