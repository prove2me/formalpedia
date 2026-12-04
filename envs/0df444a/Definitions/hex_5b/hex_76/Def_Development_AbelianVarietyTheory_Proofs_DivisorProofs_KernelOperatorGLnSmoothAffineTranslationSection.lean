-- Prove2me | Definitions.hex_5b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOperatorGLnSmoothAffineTranslationSection
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOperatorGLnSmoothAffineTranslationSection
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T11:39:28.765683+00:00
-- url     : https://prove2.me/theorems/5b76871e-8f79-57d4-ac88-cc04ecb20639
-- title:
--   Kernel Operator GLn Smooth Affine Translation Section
-- statement:
--   Definitions and structural lemmas for Kernel Operator GLn Smooth Affine Translation Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelOperatorGLnSmoothAffineTranslationSection.lean

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_7d.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandCLMInfApply
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRapidSuperpositionCharactersStatement
import Definitions.hex_7d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanMatrixSmoothingModerateGrowthStatement
import Definitions.hex_84.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralBoundSmoothStatement
import Definitions.hex_ce.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanRapidKernelOperatorCompRapidFamilyStatement
import Definitions.hex_23.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothingAffineFamilyEqIntegralKernelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
namespace GlobalTheory.JSW.MirCinf
end GlobalTheory.JSW.MirCinf


