-- Prove2me | Definitions.hex_11.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalNormOneClassEqFiniteAdelicDetClassStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalNormOneClassEqFiniteAdelicDetClassStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T12:02:00.399834+00:00
-- url     : https://prove2.me/theorems/11a6d486-f02a-551a-872c-d5435807884d
-- title:
--   Rational Norm One Class Eq Finite Adelic Det Class Statement
-- statement:
--   Definitions and structural lemmas for Rational Norm One Class Eq Finite Adelic Det Class Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RationalNormOneClassEqFiniteAdelicDetClassStatement.lean

import Mathlib
import Definitions.hex_06.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalNormOneClassEqFiniteAdelicDetClass
import Definitions.hex_fd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneFiniteAdeleDetClassOfIsDetLift
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.FullDt ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar


