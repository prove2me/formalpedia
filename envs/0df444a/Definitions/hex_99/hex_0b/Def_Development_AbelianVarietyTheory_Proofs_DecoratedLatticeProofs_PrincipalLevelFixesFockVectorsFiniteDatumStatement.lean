-- Prove2me | Definitions.hex_99.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PrincipalLevelFixesFockVectorsFiniteDatumStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PrincipalLevelFixesFockVectorsFiniteDatumStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:09:41.529572+00:00
-- url     : https://prove2.me/theorems/990b1240-3884-5bb2-a78a-cf9b7c3eb017
-- title:
--   Principal Level Fixes Fock Vectors Finite Datum Statement
-- statement:
--   Definitions and structural lemmas for Principal Level Fixes Fock Vectors Finite Datum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PrincipalLevelFixesFockVectorsFiniteDatumStatement.lean

import Mathlib
import Definitions.hex_aa.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PrincipalLevelFixesFockVectorsFiniteDatum
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_f9.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaSourceAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.LiftRows GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues
attribute [local instance] Formalism.BasicNotions.Host.cmStar


