-- Prove2me | Definitions.hex_95.hex_e5.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_LeviInductionForms
-- name    : Formalism_SharpRestriction_GrowthBounds_ScaleEdges_LeviInductionForms
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:08:57.806493+00:00
-- url     : https://prove2.me/theorems/95e5b7a1-022b-5af0-a3f6-757f4fcf4a71
-- title:
--   Levi Induction Forms
-- statement:
--   Definitions and structural lemmas for Levi Induction Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/LeviInductionForms.lean

import Definitions.hex_53.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_Lemma4OfRemainingStatements
import Definitions.hex_4c.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_MdWeightMapDomain
import Definitions.hex_1a.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LeadingDepthOneMemClosure
import Definitions.hex_c0.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_CoeUntopDLeAlt
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
import Definitions.hex_42.hex_d0.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SymbolRealisableBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
section XX
variable {O : Type} [CommRing O] [IsDomain O] {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] (F : Frames n' r) (j : ℤ)
def segW : ℤ × Fin (r + K) → (ℤ → ℕ) := fun v => Pi.single v.1 1
end XX
section Comp
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  {w : O} {Fr : Frames n' r} {Q : ℕ} {g : Matrix (Fin k) (Fin k) (WF p n')}
local notation "PP" => MvPolynomial (TV n' k) (KK O)
end Comp
end Formalism.MainNotions.Pf14


