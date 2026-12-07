-- Prove2me | Definitions.hex_95.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactWeilL2Invariant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactWeilL2Invariant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:34:44.3907+00:00
-- url     : https://prove2.me/theorems/9571f856-bafc-5118-9d87-9a945c90cf66
-- title:
--   Compact Weil L2 Invariant
-- statement:
--   Definitions and structural lemmas for Compact Weil L2 Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactWeilL2Invariant.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ef.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarAdelicVectorsBoundsPureTensorsSlices
import Definitions.hex_e5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryW
import Definitions.hex_86.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationL2Isometry
import Definitions.hex_10.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionPreservesLintegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
namespace GlobalTheory.ArchimedeanCompactL2
end GlobalTheory.ArchimedeanCompactL2


