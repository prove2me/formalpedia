-- Prove2me | Definitions.hex_e9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInvariantPlaneTransformStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInvariantPlaneTransformStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:29:17.378502+00:00
-- url     : https://prove2.me/theorems/e96561dc-3450-501d-9c73-e00dc113cd46
-- title:
--   Lattice Invariant Plane Transform Statement
-- statement:
--   Definitions and structural lemmas for Lattice Invariant Plane Transform Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeInvariantPlaneTransformStatement.lean

import Mathlib
import Definitions.hex_ce.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInvariantPlaneTransform
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo


