-- Prove2me | Definitions.hex_87.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLocalGroupContainsPrincipalCongruenceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLocalGroupContainsPrincipalCongruenceStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:34:51.457847+00:00
-- url     : https://prove2.me/theorems/87613d2d-e87a-5e76-b613-b527bded239d
-- title:
--   Chart Local Group Contains Principal Congruence Statement
-- statement:
--   Definitions and structural lemmas for Chart Local Group Contains Principal Congruence Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartLocalGroupContainsPrincipalCongruenceStatement.lean

import Mathlib
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLocalGroupContainsPrincipalCongruence
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar


