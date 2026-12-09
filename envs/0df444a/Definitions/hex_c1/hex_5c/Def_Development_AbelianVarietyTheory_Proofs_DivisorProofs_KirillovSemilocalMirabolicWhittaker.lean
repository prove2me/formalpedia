-- Prove2me | Definitions.hex_c1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KirillovSemilocalMirabolicWhittaker
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KirillovSemilocalMirabolicWhittaker
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T00:18:27.294277+00:00
-- url     : https://prove2.me/theorems/c15c918e-58a1-5c60-95b5-db76d76671fd
-- title:
--   Kirillov Semilocal Mirabolic Whittaker
-- statement:
--   Definitions and structural lemmas for Kirillov Semilocal Mirabolic Whittaker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KirillovSemilocalMirabolicWhittaker.lean

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_41.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanKernelSpanCuspFormRightInvariantOpenStatement
import Definitions.hex_fb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiLocalSpanRightInvariantOfTrivialInfinityFinsStatement
import Definitions.hex_5e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerRelationPassesToSemiLocalSpanStatement
import Definitions.hex_67.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormSemiLocalWhittakerSpaceStatement
import Definitions.hex_e9.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KirillovSemiLocalMirabolicAbstractStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix
namespace GlobalTheory.JSW.MirSemi
end GlobalTheory.JSW.MirSemi


