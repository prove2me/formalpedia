-- Prove2me | Definitions.hex_fe.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassSumTermLawStabiliserTarget
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassSumTermLawStabiliserTarget
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T15:49:38.727427+00:00
-- url     : https://prove2.me/theorems/fe06489b-4c60-51f9-bbed-8b0248206037
-- title:
--   Class Sum Term Law Stabiliser Target
-- statement:
--   Definitions and structural lemmas for Class Sum Term Law Stabiliser Target, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ClassSumTermLawStabiliserTarget.lean

import Mathlib
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Definitions.hex_ce.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FormsPin
import Definitions.hex_af.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiEntryStab
import Definitions.hex_f7.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiCpl1Stab
import Definitions.hex_04.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairKernelLawOfFiniteDatumLawStatement
import Definitions.hex_2c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumLawTopLevelStabilizerStatement
import Definitions.hex_ae.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumInvariantCBHomTwistPrimesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Forms Formalism.L2.Col Formalism.L2.DIV Formalism.HermitianLatticesTheory GlobalTheory.KerJ NumberField IsDedekindDomain Classical
namespace GlobalTheory.KerJ
end GlobalTheory.KerJ


