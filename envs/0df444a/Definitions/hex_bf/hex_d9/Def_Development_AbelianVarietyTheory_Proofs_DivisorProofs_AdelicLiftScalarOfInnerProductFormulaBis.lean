-- Prove2me | Definitions.hex_bf.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLiftScalarOfInnerProductFormulaBis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLiftScalarOfInnerProductFormulaBis
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:58:15.55122+00:00
-- url     : https://prove2.me/theorems/bfd996c6-0426-5a10-9ab6-107873cad1fd
-- title:
--   Adelic Lift Scalar Of Inner Product Formula Bis
-- statement:
--   Definitions and structural lemmas for Adelic Lift Scalar Of Inner Product Formula Bis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicLiftScalarOfInnerProductFormulaBis.lean

import Mathlib
import Definitions.hex_90.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelCOfInnerProductFormula
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow


