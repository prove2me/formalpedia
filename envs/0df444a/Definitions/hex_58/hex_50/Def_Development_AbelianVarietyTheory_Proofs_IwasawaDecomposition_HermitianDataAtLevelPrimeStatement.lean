-- Prove2me | Definitions.hex_58.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianDataAtLevelPrimeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianDataAtLevelPrimeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T06:57:22.385981+00:00
-- url     : https://prove2.me/theorems/5850e5bd-03d9-58c5-81ad-e4c18ea3b693
-- title:
--   Hermitian Data At Level Prime Statement
-- statement:
--   Definitions and structural lemmas for Hermitian Data At Level Prime Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianDataAtLevelPrimeStatement.lean

import Mathlib
import Definitions.hex_5f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianDataAtLevelPrime
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar


