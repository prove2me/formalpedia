-- Prove2me | Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
-- name    : GroundTheory_PAdicHodge_WAPeriodT
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:01:30.655009+00:00
-- url     : https://prove2.me/theorems/ac4f125a-81e3-550c-8b98-23a776d2bcae
-- title:
--   WAPeriod T
-- statement:
--   Definitions and structural lemmas for WAPeriod T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAPeriodT.lean

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Theorems.hex_af.hex_d4.Thm_GroundTheory_PAdicHodge_Laurent_IsUnitOn_inv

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
namespace GroundTheory.PAdicHodge
namespace WAPeriodT
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace Laurent WAEval Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => IsLocalRing.maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
variable (p) in

def unitInv (n : ℕ) : ℤ_[p] := ((n / p ^ n.factorization p : ℕ) : ℤ_[p]).inv
variable (p) in

def logCoeff (n : ℕ) : 𝔸 :=
  (-1) ^ (n + 1) * algebraMap (AInf ℂ_[p] p) 𝔸 (IsPerfectoidField.padicIntToWitt p (unitInv p n)) *
    IsLocalization.Away.invSelf (p : AInf ℂ_[p] p) ^ n.factorization p
variable (p) in

def logPSum (z : 𝔸) (k N : ℕ) : 𝔸 := ∑ n ∈ Finset.range N, logCoeff p (n + k) * z ^ n
variable (p) in

def logTail (ρ : Set.Ioo (0 : ℝ) 1) (z : 𝔸) (k : ℕ) : (𝓣).RobbaExt ρ :=
  limUnder atTop fun N => awayToExt p ρ (logPSum p z k N)
section Series
end Series
variable (p) in

def muA (ε : 𝒪♭) : 𝔸 := algebraMap (AInf ℂ_[p] p) 𝔸 (AInf.mu ε)
variable (p) in

def tTildeExt (ε : 𝒪♭) (ρ : Set.Ioo (0 : ℝ) 1) : (𝓣).RobbaExt ρ :=
  awayToExt p ρ (muA p ε) * logTail p ρ (muA p ε) 1
variable (p) in

def tTilde (ε : 𝒪♭) : (𝓣).RobbaTilde := (𝓣).ofRad (rhoMid p) (tTildeExt p ε (rhoMid p))
section TTilde
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
include hε hζ
end TTilde
end WAPeriodT
end GroundTheory.PAdicHodge


