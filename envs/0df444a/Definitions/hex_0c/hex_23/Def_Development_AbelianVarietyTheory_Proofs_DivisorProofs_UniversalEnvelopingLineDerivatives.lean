-- Prove2me | Definitions.hex_0c.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalEnvelopingLineDerivatives
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalEnvelopingLineDerivatives
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:20:48.532468+00:00
-- url     : https://prove2.me/theorems/0c237c9f-2d3f-5553-9234-7b991a70081f
-- title:
--   Universal Enveloping Line Derivatives
-- statement:
--   Definitions and structural lemmas for Universal Enveloping Line Derivatives, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversalEnvelopingLineDerivatives.lean

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_ae.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DopEqSum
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
namespace GlobalTheory.LeviHC.WordAlg
end GlobalTheory.LeviHC.WordAlg


