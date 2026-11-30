-- Prove2me | solution 1 for LateralTheory.E.TorSecPf.kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:59:03.067133+00:00
-- url     : https://prove2.me/submissions/b2e7b8b3-eb45-4b32-8a5f-6d6231132d54

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_14.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_TorSecPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf
open LateralTheory LateralTheory.E LateralTheory.E.TorSecPf
variable {q : ℕ} [NeZero q] {S : Type} [CommRing S] {f g : S} {ε : ZMod q → Localization.Away (f * g)}
  (hε : CompleteOrthogonalIdempotents ε)
include hε
namespace LateralTheory.E.TorSecPf
theorem _root_.solution (s : Tor f g hε →+* S) (hs : ∀ a, s (torMap f g hε a) = a) (t : Tor f g hε) (a : S)
    (h1 : ∀ k, ∃ n : ℕ, algebraMap S (Localization.Away f) a ^ n * (t : Amb f g q).1 k = 0)
    (h2 : ∀ k, ∃ n : ℕ, algebraMap S (Localization.Away g) a ^ n * (t : Amb f g q).2 k = 0) :
    ∃ N : ℕ, a ^ N * s t = 0 := by
  choose n1 hn1 using h1
  choose n2 hn2 using h2
  refine ⟨∑ k, (n1 k + n2 k), ?_⟩
  have hle : ∀ k, n1 k + n2 k ≤ ∑ k, (n1 k + n2 k) := fun k =>
    Finset.single_le_sum (f := fun k => n1 k + n2 k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hz : torMap f g hε (a ^ ∑ k, (n1 k + n2 k)) * t = 0 := by
    apply Subtype.ext
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · show algebraMap S _ (a ^ ∑ k, (n1 k + n2 k)) * (t : Amb f g q).1 k = 0
      rw [map_pow, ← Nat.sub_add_cancel ((Nat.le_add_right _ _).trans (hle k)), pow_add, mul_assoc, hn1 k, mul_zero]
    · show algebraMap S _ (a ^ ∑ k, (n1 k + n2 k)) * (t : Amb f g q).2 k = 0
      rw [map_pow, ← Nat.sub_add_cancel ((Nat.le_add_left _ _).trans (hle k)), pow_add, mul_assoc, hn2 k, mul_zero]
  have := congrArg s hz
  rwa [map_mul, hs, map_zero] at this
end LateralTheory.E.TorSecPf
