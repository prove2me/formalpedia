-- Prove2me | Definitions.hex_d2.hex_60.Def_Formalism_SharpRestriction_InertJacobiLevels_ExistsLarge
-- name    : Formalism_SharpRestriction_InertJacobiLevels_ExistsLarge
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:44:48.761861+00:00
-- url     : https://prove2.me/theorems/d2604fe8-aad9-5453-9bf9-33816178ece4
-- title:
--   Exists Large
-- statement:
--   Definitions and structural lemmas for Exists Large, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExistsLarge.lean

import Definitions.hex_fe.hex_13.Def_Formalism_SharpRestriction_InertJacobiLevels_BTopOfGe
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
open Formalism.BasicNotions NumberField
def fcOf (p t : ℝ) (o : Out) (M N : ℝ) : FC where
  Ct := t
  Cc := o.Cc
  CT2 := o.CT2
  CGam := M
  Csz := M
  Cr := 1
  CTu := o.CTu
  Cdg := o.Cdg
  C5 := o.C5
  full := o.full
  GK := ⟨M, N, N, N, N, N, N, N, N, N, N, 5, 4, 1, N⟩
  cX := ⟨1, ⟨12, 3, M⟩⟩
  P := ⟨N, N, N, N⁻¹, 10, N, N, o.CLw, o.Cj0, N, o.cw, N, N, N, N, N, N, o.CetaF, N, o.CYL, o.Cpde, o.CccK, M⟩
  T := ⟨p, o.eP, o.Cp, N, o.cTO, N, N⟩
end Formalism.MainNotions.Inhab
end


