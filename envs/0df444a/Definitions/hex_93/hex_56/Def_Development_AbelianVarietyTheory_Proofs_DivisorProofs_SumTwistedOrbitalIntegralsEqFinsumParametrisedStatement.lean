-- Prove2me | Definitions.hex_93.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumTwistedOrbitalIntegralsEqFinsumParametrisedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumTwistedOrbitalIntegralsEqFinsumParametrisedStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T19:05:40.726825+00:00
-- url     : https://prove2.me/theorems/93568da7-9df6-5f45-99bd-ff616d6b5182
-- title:
--   Sum Twisted Orbital Integrals Eq Finsum Parametrised Statement
-- statement:
--   Definitions and structural lemmas for Sum Twisted Orbital Integrals Eq Finsum Parametrised Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumTwistedOrbitalIntegralsEqFinsumParametrisedStatement.lean

import Mathlib
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumTwistedOrbitalIntegralsEqFinsumParametrised
import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical


