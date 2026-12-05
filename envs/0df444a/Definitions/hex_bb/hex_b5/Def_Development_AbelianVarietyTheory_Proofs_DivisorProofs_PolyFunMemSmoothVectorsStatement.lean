-- Prove2me | Definitions.hex_bb.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyFunMemSmoothVectorsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyFunMemSmoothVectorsStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T23:20:53.421667+00:00
-- url     : https://prove2.me/theorems/bbb5b0d1-d9d3-5e5e-9b7f-aa6acc17e919
-- title:
--   Poly Fun Mem Smooth Vectors Statement
-- statement:
--   Definitions and structural lemmas for Poly Fun Mem Smooth Vectors Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolyFunMemSmoothVectorsStatement.lean

import Mathlib
import Definitions.hex_bb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyFunMemSmoothVectors
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CentralOps
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing


