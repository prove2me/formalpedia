-- Prove2me | Definitions.hex_c7.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockDenseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockDenseStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:15:23.522179+00:00
-- url     : https://prove2.me/theorems/c777dc6e-40da-59c7-8273-5970ed134b25
-- title:
--   Polynomial Fock Dense Statement
-- statement:
--   Definitions and structural lemmas for Polynomial Fock Dense Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialFockDenseStatement.lean

import Mathlib
import Definitions.hex_d4.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockDense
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


