-- Prove2me | Definitions.hex_13.hex_a5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_QuadraticBaseChangeGL3
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_QuadraticBaseChangeGL3
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:38:44.151364+00:00
-- url     : https://prove2.me/theorems/13a545be-5f6b-59db-a21d-b51b2c0be49d
-- title:
--   Quadratic Base Change GL3
-- statement:
--   Definitions and structural lemmas for Quadratic Base Change GL3, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/QuadraticBaseChangeGL3.lean

import Definitions.hex_e0.hex_ad.Def_Formalism_LocalToGlobal_InertKernelTheory_DelPolOfTies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
namespace Formalism.L2.KerInert.QuadraticBaseChangeGL3
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2 Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelSeries
section Dict
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc] (j : ℕ)
end Dict
end Formalism.L2.KerInert.QuadraticBaseChangeGL3


