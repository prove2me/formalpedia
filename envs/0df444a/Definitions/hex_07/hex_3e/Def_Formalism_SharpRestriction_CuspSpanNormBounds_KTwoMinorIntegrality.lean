-- Prove2me | Definitions.hex_07.hex_3e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoMinorIntegrality
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_KTwoMinorIntegrality
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T22:21:40.794706+00:00
-- url     : https://prove2.me/theorems/073efffd-4abf-55e7-9a1c-bcfcefb8b3a6
-- title:
--   KTwo Minor Integrality
-- statement:
--   Definitions and structural lemmas for KTwo Minor Integrality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/KTwoMinorIntegrality.lean

import Definitions.hex_25.hex_59.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrameFixingOrbitRelation
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.KTwoMinorIntegrality
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def NormLB : Prop := ∀ (D : D7) (x : D.host.E), IsIntegral ℤ x → x ≠ 0 → 1 ≤ ∏ τ : D.what₂.Tau, ‖embS D τ x‖ ^ 2
def MinorInt : Prop := ∀ (D : D7) (X : TermTie D) (u : D.what₂.Word) (t : D.s.Term u u), LatticeIndexAndWeightTheory.FrameHyp X t →
  ∀ l, l ≤ D.R.rS → IsIntegral ℤ (Dl (X.fl t).fl (X.fl' t).fl l)
def LatSum : Prop := ∀ (ι : Type) [Fintype ι] (P : Finset (ι → ℂ)) (R : ℝ), 1 ≤ R →
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 ≤ ∏ i, ‖p i - q i‖) →
  ∑ p ∈ P, ∏ i, (max 1 (‖p i‖ / R)) ^ (-(3 : ℝ)) ≤ (64 * R) ^ (2 * Fintype.card ι)
end Formalism.MainNotions.KTwoMinorIntegrality
end


