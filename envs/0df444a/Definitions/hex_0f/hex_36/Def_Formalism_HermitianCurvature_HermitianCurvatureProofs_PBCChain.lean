-- Prove2me | Definitions.hex_0f.hex_36.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCChain
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCChain
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T21:26:49.463449+00:00
-- url     : https://prove2.me/theorems/0f36152e-ad33-58e4-a750-eb35522d8aec
-- title:
--   PBCChain
-- statement:
--   Definitions and structural lemmas for PBCChain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCChain.lean

import Definitions.hex_1c.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocSupStep
import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
section setting
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]
end setting
end
end Formalism.FourierDecayAlt.P.PBC


