-- Prove2me | Definitions.hex_b1.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeEigenvalueAtBaseFrameStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeEigenvalueAtBaseFrameStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:47:47.060496+00:00
-- url     : https://prove2.me/theorems/b1bf3332-a547-56e4-8e01-ba17218d0f2f
-- title:
--   Hecke Eigenvalue At Base Frame Statement
-- statement:
--   Definitions and structural lemmas for Hecke Eigenvalue At Base Frame Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeEigenvalueAtBaseFrameStatement.lean

import Mathlib
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeEigenvalueAtBaseFrame
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult


