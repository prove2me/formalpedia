-- Prove2me | Definitions.hex_3f.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtNonneg
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtNonneg
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-24T17:37:11.472962+00:00
-- url     : https://prove2.me/theorems/3f2b5614-c39e-4a2a-80ff-ff197580f32c
-- title:
--   Size At Nonneg
-- statement:
--   Definitions and structural lemmas for Size At Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SizeAtNonneg.lean

import Definitions.hex_85.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleOfPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField
open scoped ComplexConjugate ComplexOrder
namespace Formalism.FourierDecayAlt.P.PBA
open Formalism.FourierDecayAlt
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)] (S : C.HidaSetting E Wp Wq)
end
end Formalism.FourierDecayAlt.P.PBA


