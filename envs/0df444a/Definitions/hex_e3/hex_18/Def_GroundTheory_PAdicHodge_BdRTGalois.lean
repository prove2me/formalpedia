-- Prove2me | Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
-- name    : GroundTheory_PAdicHodge_BdRTGalois
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:54:03.834382+00:00
-- url     : https://prove2.me/theorems/e318f50d-ac57-495a-8f2d-8fea01b5f6a6
-- title:
--   Bd RTGalois
-- statement:
--   Definitions and structural lemmas for Bd RTGalois, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRTGalois.lean

import Mathlib
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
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
open Ideal WittVector IsLocalRing
namespace GroundTheory.PAdicHodge
section LogPoly
variable {R : Type*} [CommRing R]
def logPolyCoeff (k i : ℕ) : ℤ := (-1) ^ (i + 1) * ((k.factorial / i : ℕ) : ℤ)
def logPoly (k : ℕ) (z : R) : R := ∑ i ∈ Finset.Ico 1 k, (logPolyCoeff k i : R) * z ^ i
variable {B : Type*} [CommRing B] [Algebra ℚ B] {I : Ideal B} [IsAdicComplete I B]
end LogPoly
section Cp
variable {p : ℕ} [Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger ℂ_[p]) p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)
end Cp
end GroundTheory.PAdicHodge


