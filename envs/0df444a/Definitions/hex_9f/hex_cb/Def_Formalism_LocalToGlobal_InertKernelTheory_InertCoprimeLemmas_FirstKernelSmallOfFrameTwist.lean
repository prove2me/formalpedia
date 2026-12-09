-- Prove2me | Definitions.hex_9f.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FirstKernelSmallOfFrameTwist
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FirstKernelSmallOfFrameTwist
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T19:00:05.895852+00:00
-- url     : https://prove2.me/theorems/9fcbf877-e903-5c62-8291-505f967b5954
-- title:
--   First Kernel Small Of Frame Twist
-- statement:
--   Definitions and structural lemmas for First Kernel Small Of Frame Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/FirstKernelSmallOfFrameTwist.lean

import Definitions.hex_e0.hex_85.Def_Formalism_LocalToGlobal_InertKernelTheory_TranslatesOfInertKernelAtPlace
import Definitions.hex_2b.hex_d0.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FirstKernelLawGlobal
import Definitions.hex_52.hex_76.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_K1RepresentativesLTOfDictionary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker
open scoped TensorProduct
namespace Formalism.L2.KerInert.KGLt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert.KG
variable {p : ℕ} [Fact p.Prime]
end Formalism.L2.KerInert.KGLt


