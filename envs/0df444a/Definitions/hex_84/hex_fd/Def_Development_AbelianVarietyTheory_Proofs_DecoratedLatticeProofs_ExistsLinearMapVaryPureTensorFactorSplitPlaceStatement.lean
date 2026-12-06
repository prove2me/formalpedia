-- Prove2me | Definitions.hex_84.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLinearMapVaryPureTensorFactorSplitPlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLinearMapVaryPureTensorFactorSplitPlaceStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:29:01.862873+00:00
-- url     : https://prove2.me/theorems/84fd602a-b567-5f97-a691-97eb01707db3
-- title:
--   Exists Linear Map Vary Pure Tensor Factor Split Place Statement
-- statement:
--   Definitions and structural lemmas for Exists Linear Map Vary Pure Tensor Factor Split Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsLinearMapVaryPureTensorFactorSplitPlaceStatement.lean

import Mathlib
import Definitions.hex_97.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLinearMapVaryPureTensorFactorSplitPlace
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


