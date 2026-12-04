-- Prove2me | Definitions.hex_26.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OfFnSplit
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_OfFnSplit
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T21:42:56.363903+00:00
-- url     : https://prove2.me/theorems/26c0f09c-38e7-55e9-8667-54a4988a21da
-- title:
--   Of Fn Split
-- statement:
--   Definitions and structural lemmas for Of Fn Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OfFnSplit.lean

import Definitions.hex_2e.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondDefectPlusWordLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
section helpers
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]
end helpers
section lists
end lists
end
end Formalism.FourierDecayAlt.P.PBL


