-- Prove2me | Definitions.hex_dc.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitaryClosureLocalComponentsOpenStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitaryClosureLocalComponentsOpenStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:55:22.569+00:00
-- url     : https://prove2.me/theorems/dc29af53-54cb-5996-8650-f33a7b3c12a2
-- title:
--   Adelic Unitary Closure Local Components Open Statement
-- statement:
--   Definitions and structural lemmas for Adelic Unitary Closure Local Components Open Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicUnitaryClosureLocalComponentsOpenStatement.lean

import Mathlib
import Definitions.hex_27.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitaryClosureLocalComponentsOpen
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


