-- Prove2me | Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAdelicUnitaryEqMulTrivOutsidePlaceAndAtPlaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAdelicUnitaryEqMulTrivOutsidePlaceAndAtPlaStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:31:20.238688+00:00
-- url     : https://prove2.me/theorems/ab22d128-c672-5fe6-be56-8cab6598087a
-- title:
--   Finite Adelic Unitary Eq Mul Triv Outside Place And At Pla Statement
-- statement:
--   Definitions and structural lemmas for Finite Adelic Unitary Eq Mul Triv Outside Place And At Pla Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteAdelicUnitaryEqMulTrivOutsidePlaceAndAtPlaStatement.lean

import Mathlib
import Definitions.hex_a5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAdelicUnitaryEqMulTrivOutsidePlaceAndAtPla
import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_2d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteOfTrivOutside
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_52.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteInertHeckeSupportCosets
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


