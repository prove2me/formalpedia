-- Prove2me | Definitions.hex_0c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleConjFunctionalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleConjFunctionalStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T22:45:23.458603+00:00
-- url     : https://prove2.me/theorems/0c6b9f2b-3e7c-5f0a-97aa-42d4bf5667db
-- title:
--   Admissible Conj Functional Statement
-- statement:
--   Definitions and structural lemmas for Admissible Conj Functional Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdmissibleConjFunctionalStatement.lean

import Mathlib
import Definitions.hex_2d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleConjFunctional
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK


