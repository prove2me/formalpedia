-- Prove2me | Definitions.hex_19.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylLatticeExistsCofactorTwistDual
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylLatticeExistsCofactorTwistDual
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:19:11.561777+00:00
-- url     : https://prove2.me/theorems/193e784e-dccc-50b2-8dc2-57c19c1cc651
-- title:
--   Weyl Lattice Exists Cofactor Twist Dual
-- statement:
--   Definitions and structural lemmas for Weyl Lattice Exists Cofactor Twist Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeylLatticeExistsCofactorTwistDual.lean

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_6d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PosOkId
import Definitions.hex_62.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCofactorTwistHighestWeightStatement
import Definitions.hex_ab.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationRowDivSwapStatement
import Definitions.hex_ee.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowDivRowWeightStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.GO GlobalTheory.ValCmp
namespace GlobalTheory.ValCmp
end GlobalTheory.ValCmp


