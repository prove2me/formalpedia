-- Prove2me | Definitions.hex_a4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleMoveScalarPowerOfP
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleMoveScalarPowerOfP
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-17T23:31:33.080838+00:00
-- url     : https://prove2.me/theorems/a47374e7-3dda-53d2-b218-f3b390fbe645
-- title:
--   Lattice Tuple Move Scalar Power Of P
-- statement:
--   Definitions and structural lemmas for Lattice Tuple Move Scalar Power Of P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeTupleMoveScalarPowerOfP.lean

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_55.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelLatticeMovedLatticeTupleStatement
import Definitions.hex_8a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharDeterminantIdealUnitarySmulSelfDual
import Definitions.hex_11.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvalueArithmeticElementAtSiteStatement
import Definitions.hex_19.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SystemWeightsEqShiftedCharacterExponentsStatement
import Definitions.hex_c2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ToMatrixCoMulSymm
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetUnitaryAdelicPointGramStepNormOne
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteSystemRanksEqDatumRanks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TwV.Xc.MoveScal
end GlobalTheory.TwV.Xc.MoveScal
end


