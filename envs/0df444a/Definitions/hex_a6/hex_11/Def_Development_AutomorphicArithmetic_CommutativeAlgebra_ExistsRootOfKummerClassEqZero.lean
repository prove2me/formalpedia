-- Prove2me | Definitions.hex_a6.hex_11.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsRootOfKummerClassEqZero
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsRootOfKummerClassEqZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-30T00:13:14.325134+00:00
-- url     : https://prove2.me/theorems/a61140e3-595e-5a2f-8d17-55e1cd898a3d
-- title:
--   Exists Root Of Kummer Class Eq Zero
-- statement:
--   Definitions and structural lemmas for Exists Root Of Kummer Class Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsRootOfKummerClassEqZero.lean

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_1a.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_KumSExact
import Definitions.hex_65.hex_9d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EqOfUnitGlobalSectionEq
import Definitions.hex_bc.hex_fe.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_KummerClassAddOfUnitSecAdd
import Definitions.hex_78.hex_ce.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsUnitEqMultiplicativeGroupSection
import Definitions.hex_15.hex_72.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PicUnit
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_31.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchClsCocycleSecStatement
import Definitions.hex_3c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeZeroSectionClassPropertiesStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKummerTorsorSplittingKummerTorsorSplittingStatement
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerClassOfUnitCocycleNaturalAdditiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace UpperTheory.KumRoot
variable (q : ℕ) [NeZero q]
noncomputable def kp {V : Scheme.{0}} (s : Sec (tw q 1) V) : Sec Gm V :=
  Sec.map (UpperTheory.Deg2.kap q) (show Sec (UpperTheory.Deg2.T q) V from s)
end UpperTheory.KumRoot


