-- Prove2me | Definitions.hex_99.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianSetSubspaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianSetSubspaceStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:25:05.84542+00:00
-- url     : https://prove2.me/theorems/99474cfa-f862-56a6-ba43-0280745e426e
-- title:
--   Lagrangian Set Subspace Statement
-- statement:
--   Definitions and structural lemmas for Lagrangian Set Subspace Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianSetSubspaceStatement.lean

import Mathlib
import Definitions.hex_d6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianSetSubspace
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_3c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtVecMulVecRight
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch GlobalTheory.ArchSchB


