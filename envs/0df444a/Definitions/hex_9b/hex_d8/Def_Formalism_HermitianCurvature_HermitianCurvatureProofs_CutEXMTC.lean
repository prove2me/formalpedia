-- Prove2me | Definitions.hex_9b.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTC
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTC
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:17:11.935226+00:00
-- url     : https://prove2.me/theorems/9bd8366e-08ef-5da8-a3e8-915dc9e5e693
-- title:
--   Cut EXMTC
-- statement:
--   Definitions and structural lemmas for Cut EXMTC, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXMTC.lean

import Definitions.hex_7e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.CutEXMT
open Formalism.FourierDecayAlt
variable {n : ℕ}
section gam
variable {r : ℕ} {X : Type}
def Gam (p : ((Fin r → Fin r → ℂ) × X) × (G.UT r → ℂ)) : (Fin r → Fin r → ℂ) × X :=
  (Matrix.of.symm (Matrix.of p.1.1 * Wm (Matrix.of p.1.1) * G.upper p.2), p.1.2)
end gam
end Formalism.FourierDecayAlt.P.CutEXMT


