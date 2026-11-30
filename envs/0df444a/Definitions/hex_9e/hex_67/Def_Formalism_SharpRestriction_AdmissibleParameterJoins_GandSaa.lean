-- Prove2me | Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
-- name    : Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T07:44:24.177055+00:00
-- url     : https://prove2.me/theorems/9e6745c0-d3a7-47e2-891c-e509eec4ac8e
-- title:
--   Gand Saa
-- statement:
--   Definitions and structural lemmas for Gand Saa, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSaa.lean

import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
def SameServed (K : G.Consts) (A A' : GAll) (p : ℕ) : Prop :=
  (GC.VV A.X K A.a A.b p).image Formalism.HC.Frame.A.val = (GC.VV A'.X K A'.a A'.b p).image Formalism.HC.Frame.A.val ∧
  GC.Sig A.X K A.a A.b p = GC.Sig A'.X K A'.a A'.b p ∧
  GC.tauP A.X K A.a A.b p = GC.tauP A'.X K A'.a A'.b p ∧
  GC.ioP A.X K A.a A.b p = GC.ioP A'.X K A'.a A'.b p ∧
  ∀ t0 ∈ GC.VV A.X K A.a A.b p, ∀ t0' : GC.HH A'.D, t0.val = t0'.val →
    GC.kapv A.X K A.a A.b p t0 = GC.kapv A'.X K A'.a A'.b p t0' ∧
    GC.Sv A.X K A.a A.b p t0 = GC.Sv A'.X K A'.a A'.b p t0'
variable {eps : ℝ} (Fm : FamP eps)
end Formalism.MainNotions.J


