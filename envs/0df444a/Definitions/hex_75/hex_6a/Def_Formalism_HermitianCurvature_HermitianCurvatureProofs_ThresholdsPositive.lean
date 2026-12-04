-- Prove2me | Definitions.hex_75.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThresholdsPositive
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_ThresholdsPositive
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T19:11:48.338658+00:00
-- url     : https://prove2.me/theorems/756a65c8-0464-5a7a-a71b-27939eba5637
-- title:
--   Thresholds Positive
-- statement:
--   Definitions and structural lemmas for Thresholds Positive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ThresholdsPositive.lean

import Definitions.hex_e1.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.PBASM
open Formalism.FourierDecayAlt NumberField
noncomputable section
section thr
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
  {Cb Cc : ℝ} {S : C.HidaSetting E Wp Wq} {p : ∀ v, KB.Pl (D.parOf S v) (Wp (S.pl v)) (Wq (S.pl v))}
  {f : ∀ v : Fin S.f, B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))} {χ : ℝ → ℝ} {A₀ : ℝ}
end thr
end
end Formalism.FourierDecayAlt.P.PBASM
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P


