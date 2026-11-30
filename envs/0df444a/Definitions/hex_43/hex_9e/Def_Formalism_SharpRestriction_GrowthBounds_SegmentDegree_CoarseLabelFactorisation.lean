-- Prove2me | Definitions.hex_43.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CoarseLabelFactorisation
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CoarseLabelFactorisation
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:58:56.24181+00:00
-- url     : https://prove2.me/theorems/439ef7d7-fa45-5116-ad6d-7e71cac29d7c
-- title:
--   Coarse Label Factorisation
-- statement:
--   Definitions and structural lemmas for Coarse Label Factorisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/CoarseLabelFactorisation.lean

import Definitions.hex_b0.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopDegreeComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
section Per
variable {n' r : ℕ} [NeZero n'] [NeZero r] {F : Frames n' r} {L₁ N₁ : ℕ}
end Per
section Lab
variable {n' r : ℕ} [NeZero n'] [NeZero r] (X : Dat n' r) (p K : ℕ)
open Classical in

def ellExp (l : Fin n' × Fin (r + K) →₀ ℕ) (j : ℤ) : ℤ × Fin (r + K) →₀ ℕ :=
  Finsupp.onFinset (X.toLate j ×ˢ (Finset.univ : Finset (Fin (r + K))))
    (fun v => if v.1 ∈ X.toLate j then l (posOf n' v.1, v.2) / p ^ X.F.dist j v.1 else 0)
    (fun v hv => by
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_univ _⟩
      by_contra h
      exact hv (if_neg h))
end Lab
end Formalism.MainNotions.SelectionLemmas.Pf


