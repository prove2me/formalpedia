-- Prove2me | Definitions.hex_cd.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBLiftV
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBLiftV
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T19:41:03.158863+00:00
-- url     : https://prove2.me/theorems/cd8bbd99-2f64-55e7-9acf-7e725728a051
-- title:
--   PBBLift V
-- statement:
--   Definitions and structural lemmas for PBBLift V, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBBLiftV.lean

import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.PBB
open Finset Filter Topology NumberField MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Classical
section lift
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]
end lift
end
end Formalism.FourierDecayAlt.P.PBB
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt
end Formalism.FourierDecayAlt.P


