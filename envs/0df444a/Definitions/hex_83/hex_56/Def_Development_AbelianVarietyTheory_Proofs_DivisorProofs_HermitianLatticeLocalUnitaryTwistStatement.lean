-- Prove2me | Definitions.hex_83.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeLocalUnitaryTwistStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeLocalUnitaryTwistStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T13:38:11.910385+00:00
-- url     : https://prove2.me/theorems/83566855-e5fd-5974-9dd8-01e15c1d0f3a
-- title:
--   Hermitian Lattice Local Unitary Twist Statement
-- statement:
--   Definitions and structural lemmas for Hermitian Lattice Local Unitary Twist Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianLatticeLocalUnitaryTwistStatement.lean

import Mathlib
import Definitions.hex_10.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeLocalUnitaryTwist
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


