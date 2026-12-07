-- Prove2me | Definitions.hex_76.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothPureTensorsSeparateTensorProductStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothPureTensorsSeparateTensorProductStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:58:47.06848+00:00
-- url     : https://prove2.me/theorems/76b0b5b1-032a-5e27-9b95-bf340a487913
-- title:
--   Smooth Pure Tensors Separate Tensor Product Statement
-- statement:
--   Definitions and structural lemmas for Smooth Pure Tensors Separate Tensor Product Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothPureTensorsSeparateTensorProductStatement.lean

import Mathlib
import Definitions.hex_7e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothPureTensorsSeparateTensorProduct
import Definitions.hex_0e.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsAdelicChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped InnerProductSpace


