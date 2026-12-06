-- Prove2me | Definitions.hex_fd.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualLatticeBoundedDenominatorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualLatticeBoundedDenominatorStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:10:52.171722+00:00
-- url     : https://prove2.me/theorems/fdaebcef-b11a-5f6d-b2b6-955c3d23bc5b
-- title:
--   Trace Dual Lattice Bounded Denominator Statement
-- statement:
--   Definitions and structural lemmas for Trace Dual Lattice Bounded Denominator Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceDualLatticeBoundedDenominatorStatement.lean

import Mathlib
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualLatticeBoundedDenominator
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_08.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulIntSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDenom
open scoped TensorProduct NNReal Matrix


