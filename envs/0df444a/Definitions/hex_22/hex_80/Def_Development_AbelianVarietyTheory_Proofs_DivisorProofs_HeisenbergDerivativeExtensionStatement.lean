-- Prove2me | Definitions.hex_22.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergDerivativeExtensionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergDerivativeExtensionStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:26:03.528873+00:00
-- url     : https://prove2.me/theorems/2280ed59-c509-5911-9aa9-83355c51d022
-- title:
--   Heisenberg Derivative Extension Statement
-- statement:
--   Definitions and structural lemmas for Heisenberg Derivative Extension Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergDerivativeExtensionStatement.lean

import Mathlib
import Definitions.hex_c1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergDerivativeExtension
import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv


