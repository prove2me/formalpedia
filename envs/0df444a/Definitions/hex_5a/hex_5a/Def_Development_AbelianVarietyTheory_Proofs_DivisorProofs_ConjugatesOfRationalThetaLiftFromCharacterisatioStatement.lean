-- Prove2me | Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatesOfRationalThetaLiftFromCharacterisatioStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatesOfRationalThetaLiftFromCharacterisatioStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-09T20:57:22.587845+00:00
-- url     : https://prove2.me/theorems/5a5a8723-4811-5cfc-98ca-7e2eb406ec70
-- title:
--   Conjugates Of Rational Theta Lift From Characterisatio Statement
-- statement:
--   Definitions and structural lemmas for Conjugates Of Rational Theta Lift From Characterisatio Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugatesOfRationalThetaLiftFromCharacterisatioStatement.lean

import Mathlib
import Definitions.hex_2b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatesOfRationalThetaLiftFromCharacterisatio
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


