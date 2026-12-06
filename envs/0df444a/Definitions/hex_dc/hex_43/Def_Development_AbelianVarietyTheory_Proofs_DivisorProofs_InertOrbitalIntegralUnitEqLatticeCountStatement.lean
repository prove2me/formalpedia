-- Prove2me | Definitions.hex_dc.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertOrbitalIntegralUnitEqLatticeCountStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertOrbitalIntegralUnitEqLatticeCountStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:06:45.505696+00:00
-- url     : https://prove2.me/theorems/dc43b278-f34f-5f3f-9d31-a9d27a437424
-- title:
--   Inert Orbital Integral Unit Eq Lattice Count Statement
-- statement:
--   Definitions and structural lemmas for Inert Orbital Integral Unit Eq Lattice Count Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertOrbitalIntegralUnitEqLatticeCountStatement.lean

import Mathlib
import Definitions.hex_fd.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertOrbitalIntegralUnitEqLatticeCount
import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_55.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceKappaOrbitalUnitEqSignedLatticeSumImpo
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


