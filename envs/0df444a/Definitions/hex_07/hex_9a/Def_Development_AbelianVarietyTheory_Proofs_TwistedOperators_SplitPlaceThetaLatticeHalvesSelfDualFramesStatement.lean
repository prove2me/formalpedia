-- Prove2me | Definitions.hex_07.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceThetaLatticeHalvesSelfDualFramesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceThetaLatticeHalvesSelfDualFramesStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T03:42:48.303901+00:00
-- url     : https://prove2.me/theorems/079a523e-fc14-507d-a8f8-e20901e707ba
-- title:
--   Split Place Theta Lattice Halves Self Dual Frames Statement
-- statement:
--   Definitions and structural lemmas for Split Place Theta Lattice Halves Self Dual Frames Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitPlaceThetaLatticeHalvesSelfDualFramesStatement.lean

import Mathlib
import Definitions.hex_1d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceThetaLatticeHalvesSelfDualFrames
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


