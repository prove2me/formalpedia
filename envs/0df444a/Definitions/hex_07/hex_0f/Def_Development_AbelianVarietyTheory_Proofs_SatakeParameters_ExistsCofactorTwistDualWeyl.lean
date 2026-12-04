-- Prove2me | Definitions.hex_07.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCofactorTwistDualWeyl
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCofactorTwistDualWeyl
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:04:17.362643+00:00
-- url     : https://prove2.me/theorems/070f9eb4-f8e3-5e96-b732-d0705a493fad
-- title:
--   Exists Cofactor Twist Dual Weyl
-- statement:
--   Definitions and structural lemmas for Exists Cofactor Twist Dual Weyl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCofactorTwistDualWeyl.lean

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_6d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PosOkId
import Definitions.hex_4d.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GenMDetNeZeroOfNontrivial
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


