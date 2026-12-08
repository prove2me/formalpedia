-- Prove2me | Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KirillovSemiLocalMirabolicAbstract
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KirillovSemiLocalMirabolicAbstract
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T07:03:37.297303+00:00
-- url     : https://prove2.me/theorems/e5abcfec-836b-5212-bc59-106e70fd6578
-- title:
--   Kirillov Semi Local Mirabolic Abstract
-- statement:
--   Definitions and structural lemmas for Kirillov Semi Local Mirabolic Abstract, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KirillovSemiLocalMirabolicAbstract.lean

import Mathlib
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_3b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiLocalKirillovArchimedeanKernelComplexPlacesStatement
import Definitions.hex_61.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqOnMirabolicOfSlicesFinitePlacesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix MeasureTheory
namespace GlobalTheory.JSW.MirSemi
end GlobalTheory.JSW.MirSemi


