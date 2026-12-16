-- Prove2me | Definitions.hex_01.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicWeilRepUnitaryPairSchroedingerModelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicWeilRepUnitaryPairSchroedingerModelStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:40:26.693489+00:00
-- url     : https://prove2.me/theorems/01d134c4-7146-50d0-8837-81cbfa5f1c6a
-- title:
--   Exists Adelic Weil Rep Unitary Pair Schroedinger Model Statement
-- statement:
--   Definitions and structural lemmas for Exists Adelic Weil Rep Unitary Pair Schroedinger Model Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdelicWeilRepUnitaryPairSchroedingerModelStatement.lean

import Mathlib
import Definitions.hex_dd.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicWeilRepUnitaryPairSchroedingerModel
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr)
attribute [local instance] Formalism.BasicNotions.Host.cmStar


