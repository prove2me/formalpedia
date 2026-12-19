-- Prove2me | Definitions.hex_8e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAdmissibleHeckeProjectionNonvanishingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAdmissibleHeckeProjectionNonvanishingStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T18:44:55.307022+00:00
-- url     : https://prove2.me/theorems/8ea2a3a9-a2f4-5a35-b8ad-8e17ee543f7c
-- title:
--   Exists Admissible Hecke Projection Nonvanishing Statement
-- statement:
--   Definitions and structural lemmas for Exists Admissible Hecke Projection Nonvanishing Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAdmissibleHeckeProjectionNonvanishingStatement.lean

import Mathlib
import Definitions.hex_db.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAdmissibleHeckeProjectionNonvanishing
import Definitions.hex_96.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsZetaTW
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamFROfIsLamF
import Definitions.hex_96.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamFR2
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_1a.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThNSpec
import Definitions.hex_33.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OpLDOneSubMemTriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.CyclotomicQExpansion GlobalTheory.KummerEisensteinGalois GlobalTheory.K4
open scoped TensorProduct MatrixGroups Matrix
open GlobalTheory.LambdaValuationPowers


