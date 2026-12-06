-- Prove2me | Definitions.hex_1a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionSplitProductDatumIsPureTensorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionSplitProductDatumIsPureTensorStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:41:11.075037+00:00
-- url     : https://prove2.me/theorems/1ada0e27-bba3-50fd-9b72-d8f064e10c69
-- title:
--   Theta Function Split Product Datum Is Pure Tensor Statement
-- statement:
--   Definitions and structural lemmas for Theta Function Split Product Datum Is Pure Tensor Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaFunctionSplitProductDatumIsPureTensorStatement.lean

import Mathlib
import Definitions.hex_c2.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionSplitProductDatumIsPureTensor
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar


