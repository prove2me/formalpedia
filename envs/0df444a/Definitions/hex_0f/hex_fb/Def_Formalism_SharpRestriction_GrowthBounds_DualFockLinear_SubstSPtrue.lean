-- Prove2me | Definitions.hex_0f.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstSPtrue
-- name    : Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstSPtrue
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:21:11.438472+00:00
-- url     : https://prove2.me/theorems/0ffb5972-7959-5d98-b77b-0379eb8b0959
-- title:
--   Subst SPtrue
-- statement:
--   Definitions and structural lemmas for Subst SPtrue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/SubstSPtrue.lean

import Definitions.hex_0e.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstDtop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.G.WittFrameLocaliserOrders MvPolynomial
section Inj
variable {n' r : ℕ} [NeZero n']
end Inj
def SPR (R : Type) [CommRing R] (p : ℕ) {n' r k : ℕ} [NeZero n'] (F : Frames n' r) (hrk : r ≤ k) (c' Q : ℕ) :
    MvPolynomial (TV n' k) R :=
  (∏ j ∈ Finset.range F.J,
      (pmat R hrk (fun l => posOf n' (F.fr (j : ℤ) l.val)) (fun l => p ^ (zF F (j : ℤ) - F.fr (j : ℤ) l.val).toNat)).det ^
        alpha p F k (j : ℤ)) ^ c' *
    (∏ j ∈ Finset.range F.J,
      (pmat R hrk (fun l => posOf n' (F.fr (j : ℤ) l.val)) (fun l => p ^ (zF F (j : ℤ) - F.fr (j : ℤ) l.val).toNat)).det ^
        c') *
    ∏ s ∈ F.TT, (pmat R hrk (fun l => posOf n' (Arow F (s.val : ℤ) l.val))
      (fun l => p ^ ((s.val : ℤ) - Arow F (s.val : ℤ) l.val).toNat)).det ^ ((2 * Q + 3) * c' + k * Q)
end Formalism.MainNotions.TestSideCounting


