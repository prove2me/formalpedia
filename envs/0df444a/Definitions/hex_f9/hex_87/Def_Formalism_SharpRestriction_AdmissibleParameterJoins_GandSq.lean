-- Prove2me | Definitions.hex_f9.hex_87.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSq
-- name    : Formalism_SharpRestriction_AdmissibleParameterJoins_GandSq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T09:19:47.262667+00:00
-- url     : https://prove2.me/theorems/f9871609-3690-4e29-89d4-01a7a27a2a0f
-- title:
--   Gand Sq
-- statement:
--   Definitions and structural lemmas for Gand Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSq.lean

import Definitions.hex_07.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSp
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
open MvPowerSeries Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
section G1
variable {p : ℕ} [Fact p.Prime] (g : G1 p) {σ τ : Type}
end G1
section Lin
variable {Z E Kap : Type} {R : Type} [CommRing R]
def IsLin [Fintype Z] (f : MvPowerSeries Z R) : Prop :=
  f = ∑ z, C (coeff (Finsupp.single z 1) f) * X z
end Lin
end Formalism.MainNotions.J


