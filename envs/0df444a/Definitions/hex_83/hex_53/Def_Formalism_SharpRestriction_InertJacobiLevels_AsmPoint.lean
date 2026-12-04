-- Prove2me | Definitions.hex_83.hex_53.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmPoint
-- name    : Formalism_SharpRestriction_InertJacobiLevels_AsmPoint
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T04:44:38.176579+00:00
-- url     : https://prove2.me/theorems/8353d13a-3c60-5f7c-9a0f-c4544dfa568c
-- title:
--   Asm Point
-- statement:
--   Definitions and structural lemmas for Asm Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/AsmPoint.lean

import Definitions.hex_0d.hex_0f.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField
abbrev wtOf (D : D7) (a : ℕ → ℤ) : D.host.TT → ℤ := fun t => a (t : D.R.A).val
abbrev kapX (sc : Scale) (C : FC) (X : Core) (Del : ℝ) : KapI := kapIOf X.1 sc ((X.1.k : ℝ) * (4 * Del)) C.GK
abbrev epX (sc : Scale) (C : FC) (X : Core) : ℕ → ℕ := epOf C.cX.Ce X.1 sc
end Formalism.MainNotions.Inhab
end


