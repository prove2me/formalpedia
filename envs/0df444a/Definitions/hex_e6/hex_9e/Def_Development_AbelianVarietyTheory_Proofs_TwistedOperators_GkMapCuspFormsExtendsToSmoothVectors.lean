-- Prove2me | Definitions.hex_e6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GkMapCuspFormsExtendsToSmoothVectors
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_GkMapCuspFormsExtendsToSmoothVectors
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:32:33.869487+00:00
-- url     : https://prove2.me/theorems/e69ec9ca-6000-50ab-928d-c9f2ba163d08
-- title:
--   Gk Map Cusp Forms Extends To Smooth Vectors
-- statement:
--   Definitions and structural lemmas for Gk Map Cusp Forms Extends To Smooth Vectors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GkMapCuspFormsExtendsToSmoothVectors.lean

import Mathlib
import Definitions.hex_d1.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_KTypeExtension
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_5e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GKModuleMapCuspFormsExtendsMultiplicitySpaceStatement
import Definitions.hex_89.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemKFinOfMemLowT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
  MeasureTheory NumberField Matrix
namespace GlobalTheory.GKExtensionToSmoothVectors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.GKExtensionToSmoothVectors


