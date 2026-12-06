-- Prove2me | Definitions.hex_f6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLagrangianSubspaceExistsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLagrangianSubspaceExistsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:46:10.280634+00:00
-- url     : https://prove2.me/theorems/f63a5511-4d9e-5f55-be24-6a8f59f88aba
-- title:
--   Rational Lagrangian Subspace Exists Statement
-- statement:
--   Definitions and structural lemmas for Rational Lagrangian Subspace Exists Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalLagrangianSubspaceExistsStatement.lean

import Mathlib
import Definitions.hex_c9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLagrangianSubspaceExists
import Definitions.hex_db.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulTransposeInjective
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixedLagr
open GlobalTheory.Doubling (absE)


