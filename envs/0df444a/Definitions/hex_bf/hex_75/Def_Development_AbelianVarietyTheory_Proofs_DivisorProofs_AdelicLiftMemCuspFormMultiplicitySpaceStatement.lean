-- Prove2me | Definitions.hex_bf.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLiftMemCuspFormMultiplicitySpaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLiftMemCuspFormMultiplicitySpaceStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:16:21.447494+00:00
-- url     : https://prove2.me/theorems/bf757777-7730-5290-ad87-4ed947c310f3
-- title:
--   Adelic Lift Mem Cusp Form Multiplicity Space Statement
-- statement:
--   Definitions and structural lemmas for Adelic Lift Mem Cusp Form Multiplicity Space Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicLiftMemCuspFormMultiplicitySpaceStatement.lean

import Mathlib
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLiftMemCuspFormMultiplicitySpace
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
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


