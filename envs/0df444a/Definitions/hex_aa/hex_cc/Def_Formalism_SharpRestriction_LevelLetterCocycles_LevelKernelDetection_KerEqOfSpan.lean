-- Prove2me | Definitions.hex_aa.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_KerEqOfSpan
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_KerEqOfSpan
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T20:31:26.735165+00:00
-- url     : https://prove2.me/theorems/aacc5505-51c0-4db0-b2fc-0aa4419112cb
-- title:
--   Ker Eq Of Span
-- statement:
--   Definitions and structural lemmas for Ker Eq Of Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/KerEqOfSpan.lean

import Mathlib
import Definitions.hex_df.hex_09.Def_Formalism_DistinguishedUnitIdeals_UnivPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.Ln03.K8
open Formalism.ExponentWindows
abbrev GrQ {LL D : Type} [Field LL] [AddCommGroup D] [Module LL D] (F : ℤ → Submodule LL D) : Type :=
  ↥(Submodule.pi Set.univ fun k : ℤ => F (-k)) ⧸
    ((Submodule.pi Set.univ fun k : ℤ => F (1 - k)).comap (Submodule.pi Set.univ fun k : ℤ => F (-k)).subtype)
end Formalism.MainNotions.N.Ln03.K8


