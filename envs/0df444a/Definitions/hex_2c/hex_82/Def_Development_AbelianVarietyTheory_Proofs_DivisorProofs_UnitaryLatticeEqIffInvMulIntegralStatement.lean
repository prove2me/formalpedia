-- Prove2me | Definitions.hex_2c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLatticeEqIffInvMulIntegralStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLatticeEqIffInvMulIntegralStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T13:36:07.444128+00:00
-- url     : https://prove2.me/theorems/2c824809-1c26-5ca4-80f2-544997bc7763
-- title:
--   Unitary Lattice Eq Iff Inv Mul Integral Statement
-- statement:
--   Definitions and structural lemmas for Unitary Lattice Eq Iff Inv Mul Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLatticeEqIffInvMulIntegralStatement.lean

import Mathlib
import Definitions.hex_93.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLatticeEqIffInvMulIntegral
import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_55.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceKappaOrbitalUnitEqSignedLatticeSumImpo
import Definitions.hex_08.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelLat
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
open GlobalTheory.UnitLemma GlobalTheory.InertUnitOrb


