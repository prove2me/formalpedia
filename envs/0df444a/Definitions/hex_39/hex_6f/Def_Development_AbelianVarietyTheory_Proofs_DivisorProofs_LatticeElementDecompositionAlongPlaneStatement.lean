-- Prove2me | Definitions.hex_39.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeElementDecompositionAlongPlaneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeElementDecompositionAlongPlaneStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T20:37:29.367319+00:00
-- url     : https://prove2.me/theorems/396ff7df-f1e2-59db-8e5e-f7138f12e51e
-- title:
--   Lattice Element Decomposition Along Plane Statement
-- statement:
--   Definitions and structural lemmas for Lattice Element Decomposition Along Plane Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeElementDecompositionAlongPlaneStatement.lean

import Mathlib
import Definitions.hex_aa.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeElementDecompositionAlongPlane
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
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
open scoped GlobalTheory.VacAny


