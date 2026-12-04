-- Prove2me | Definitions.hex_e8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedBaseChangeEqOfSatakeEq
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedBaseChangeEqOfSatakeEq
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T16:41:54.037967+00:00
-- url     : https://prove2.me/theorems/e8af7faf-2266-54d9-83ce-6ad24f210c38
-- title:
--   Unramified Base Change Eq Of Satake Eq
-- statement:
--   Definitions and structural lemmas for Unramified Base Change Eq Of Satake Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnramifiedBaseChangeEqOfSatakeEq.lean

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_bc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BcParamEqOfSatUEq
import Theorems.hex_46.hex_0e.Thm_GlobalTheory_LGrp_bcParam_of_weylConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SatBcInj
open Formalism.UG GlobalTheory.InertThetaCompare GlobalTheory.LFun.Orbit Formalism.MainNotions.N
open GlobalTheory.IndefiniteRowSideFullHecke.InertPlaceSetting (labInd)
open GlobalTheory.LGrp (WeylConjU bcParam bcParam_of_weylConj)
variable {m : ℕ}
def monoJ (a : Fin m → ℤ) (γ : Fin m → ℂ) : ℂ := ∏ i, γ i ^ a i
def actJ (w : Sgn m) (γ : Fin m → ℂ) : Fin m → ℂ := fun i => γ (w.1 i) ^ (w.2 i : ℤ)
def evJ (c : (Fin m → ℤ) →₀ ℂ) (γ : Fin m → ℂ) : ℂ := ∑ a ∈ c.support, c a * monoJ a γ
def symJ (a : Fin m → ℤ) (γ : Fin m → ℂ) : ℂ := ∑ w : Sgn m, monoJ a (actJ w γ)
def coinv (w : Sgn m) (b : Fin m → ℤ) : Fin m → ℤ := fun i => w.2 i * b (w.1 i)
section Local
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n q : ℕ} {ϖ : L}
  [CompleteSpace L]
end Local
end GlobalTheory.SatBcInj
end


