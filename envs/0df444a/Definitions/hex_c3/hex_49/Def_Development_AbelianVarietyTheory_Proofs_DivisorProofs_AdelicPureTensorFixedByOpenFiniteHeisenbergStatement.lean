-- Prove2me | Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicPureTensorFixedByOpenFiniteHeisenbergStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicPureTensorFixedByOpenFiniteHeisenbergStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T23:03:19.946735+00:00
-- url     : https://prove2.me/theorems/c3491d50-46ce-5c41-9dd5-595ca41d4555
-- title:
--   Adelic Pure Tensor Fixed By Open Finite Heisenberg Statement
-- statement:
--   Definitions and structural lemmas for Adelic Pure Tensor Fixed By Open Finite Heisenberg Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicPureTensorFixedByOpenFiniteHeisenbergStatement.lean

import Mathlib
import Definitions.hex_ea.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicPureTensorFixedByOpenFiniteHeisenberg
import Mathlib
import Definitions.hex_5d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedSpaceVecPairAsAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix ENNReal Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar


