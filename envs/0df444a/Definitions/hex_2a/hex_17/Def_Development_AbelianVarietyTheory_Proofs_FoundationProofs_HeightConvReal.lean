-- Prove2me | Definitions.hex_2a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeightConvReal
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeightConvReal
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T18:47:38.143333+00:00
-- url     : https://prove2.me/theorems/2a17356c-3ff4-56a0-9601-70cfb2702b2f
-- title:
--   Height Conv Real
-- statement:
--   Definitions and structural lemmas for Height Conv Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeightConvReal.lean

import Mathlib
import Definitions.hex_8a.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LocalMajorantConvergence
import Definitions.hex_e5.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RealDoublingNormStatement
import Definitions.hex_23.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MatrixEntryNormSumUpperRightBlockElementPLe
import Definitions.hex_01.hex_cf.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasUpq
import Definitions.hex_88.hex_53.Def_Formalism_LocalRingCardinality_SpanPowerMembership_SignSplitEquivInl
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_86.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignFrameUnitaryIsoStatement
import Definitions.hex_a5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SingularValuesSubmatrixStatement
import Definitions.hex_7f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CartanOffBlockSubmatrixStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.LocalMajorantConvergence
noncomputable section
namespace GlobalTheory.RealHeight
end GlobalTheory.RealHeight


