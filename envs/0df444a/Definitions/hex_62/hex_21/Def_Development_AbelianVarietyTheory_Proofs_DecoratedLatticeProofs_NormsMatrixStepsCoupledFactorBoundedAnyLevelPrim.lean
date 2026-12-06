-- Prove2me | Definitions.hex_62.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormsMatrixStepsCoupledFactorBoundedAnyLevelPrim
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormsMatrixStepsCoupledFactorBoundedAnyLevelPrim
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T23:06:30.545211+00:00
-- url     : https://prove2.me/theorems/62219a4e-68e2-5ab3-9dca-6b70cb099c78
-- title:
--   Norms Matrix Steps Coupled Factor Bounded Any Level Prim
-- statement:
--   Definitions and structural lemmas for Norms Matrix Steps Coupled Factor Bounded Any Level Prim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormsMatrixStepsCoupledFactorBoundedAnyLevelPrim.lean

import Mathlib
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColHeightSharpWith
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_20.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnNormsOf
import Definitions.hex_ce.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardOrbitsLeExp
import Definitions.hex_39.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NcardYbSetLe
import Definitions.hex_10.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixEntryFiniteDatumBoundedLevelSizeStatement
import Definitions.hex_ca.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FirstCoupledKernelFiniteDatumLevelSizeStatement
import Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastKernelFiniteDatumBoundedLevelSizeStatement
import Definitions.hex_a7.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardMatrixStepIndicesLeExpStatement
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainKernelBoundAtEmbeddingAnyLevelPrimeStatement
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
namespace GlobalTheory.Core.Ht2
end GlobalTheory.Core.Ht2


