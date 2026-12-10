-- Prove2me | Definitions.hex_e7.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BadShareSizeBoundsAlongFamilyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BadShareSizeBoundsAlongFamilyStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T11:00:27.71618+00:00
-- url     : https://prove2.me/theorems/e797b228-b531-5542-8782-0fdaf95ae527
-- title:
--   Bad Share Size Bounds Along Family Statement
-- statement:
--   Definitions and structural lemmas for Bad Share Size Bounds Along Family Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BadShareSizeBoundsAlongFamilyStatement.lean

import Mathlib
import Definitions.hex_f0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BadShareSizeBoundsAlongFamily
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_GreenSeriesSt
import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.ShareOn Formalism.MainNotions.ArithmeticCylinders


