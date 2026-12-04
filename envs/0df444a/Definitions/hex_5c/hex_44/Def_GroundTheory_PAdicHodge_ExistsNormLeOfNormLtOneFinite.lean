-- Prove2me | Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
-- name    : GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T16:29:26.229469+00:00
-- url     : https://prove2.me/theorems/5c44df78-9739-5edb-8413-3f5a579aa6a6
-- title:
--   Exists Norm Le Of Norm Lt One Finite
-- statement:
--   Definitions and structural lemmas for Exists Norm Le Of Norm Lt One Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsNormLeOfNormLtOneFinite.lean

import Mathlib
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open _root_.WittVector IsLocalRing
namespace GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
section Span
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
def thetaLogSet : Set (PadicAlgCl p) :=
  {s | s ∈ K ∧ ∃ (x : 𝒪♭) (hx : PreTilt.untilt x - 1 ∈ Ideal.span {(p : 𝒪)}), x ≠ 0 ∧
    (∀ σ : Gal(PadicAlgCl p/K),
      σ • ((PreTilt.untilt x : 𝒪) : ℂ_[p]) = ((PreTilt.untilt x : 𝒪) : ℂ_[p])) ∧
    ((ACris.theta ℂ_[p] p (ACris.logTeich hx) : 𝒪) : ℂ_[p]) = ((s : PadicAlgCl p) : ℂ_[p])}
variable {K}
end Span
section Contradiction
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)
local instance instNeZeroPowPrime' (n : ℕ) : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
end Contradiction
end GroundTheory.PAdicHodge


