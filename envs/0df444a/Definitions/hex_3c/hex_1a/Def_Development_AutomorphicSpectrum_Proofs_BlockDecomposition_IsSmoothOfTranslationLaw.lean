-- Prove2me | Definitions.hex_3c.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothOfTranslationLaw
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothOfTranslationLaw
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:58:44.190808+00:00
-- url     : https://prove2.me/theorems/3c1a3b25-f620-415b-8f68-ca86255dfbd8
-- title:
--   Is Smooth Of Translation Law
-- statement:
--   Definitions and structural lemmas for Is Smooth Of Translation Law, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsSmoothOfTranslationLaw.lean

import Mathlib
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.GodementSectionLocal
open scoped ValuativeRel
namespace GlobalTheory.CompanionTheory.GodementFix
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
end GlobalTheory.CompanionTheory.GodementFix


