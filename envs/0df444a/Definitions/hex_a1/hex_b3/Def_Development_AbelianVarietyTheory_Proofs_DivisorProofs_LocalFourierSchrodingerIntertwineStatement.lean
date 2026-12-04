-- Prove2me | Definitions.hex_a1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFourierSchrodingerIntertwineStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFourierSchrodingerIntertwineStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T19:27:05.145779+00:00
-- url     : https://prove2.me/theorems/a1b337d0-cd4d-508f-a407-911670d733e4
-- title:
--   Local Fourier Schrodinger Intertwine Statement
-- statement:
--   Definitions and structural lemmas for Local Fourier Schrodinger Intertwine Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFourierSchrodingerIntertwineStatement.lean

import Mathlib
import Definitions.hex_dd.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFourierSchrodingerIntertwine
import Mathlib
import Definitions.hex_72.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualFor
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeylFour
open scoped GlobalTheory.VacAny


