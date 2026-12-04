-- Prove2me | Definitions.hex_0b.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DlAppendSingle
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL3_DlAppendSingle
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T15:24:20.796385+00:00
-- url     : https://prove2.me/theorems/0b55f6b8-7059-52a1-a541-1c6dea71ba80
-- title:
--   Dl Append Single
-- statement:
--   Definitions and structural lemmas for Dl Append Single, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/DlAppendSingle.lean

import Mathlib
import Definitions.hex_23.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IntegralityIffAwayAtD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
section Pd
variable {σ : Type*} {p : ℕ} [Fact p.Prime]
end Pd
section Der
variable {D : D7} {N N' : ℕ} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
local notation "Ser" => MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]
def Dl (l : List (Matrix (Fin N') (Fin N) D.host.E)) (F : Ser) : Ser :=
  l.foldr (fun y' G => der D lam y' G) F
variable {lam}
end Der
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC


