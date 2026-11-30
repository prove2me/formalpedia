-- Prove2me | Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
-- name    : GroundTheory_PAdicHodge_ExtRobbaDMSplit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:56:37.31491+00:00
-- url     : https://prove2.me/theorems/d486e50b-1b8c-5112-82f5-de8fbc237451
-- title:
--   Ext Robba DMSplit
-- statement:
--   Definitions and structural lemmas for Ext Robba DMSplit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean

import Mathlib
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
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
set_option linter.unusedSectionVars false
namespace GroundTheory.PAdicHodge
open Laurent Filter Topology
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
def splitS (θ : ℝ) (x : Γ) : Γ :=
  T.ofCoeff fun n => if ‖T.coeff x n‖ < θ then T.coeff x n else 0
def splitB (θ : ℝ) (x : Γ) : Γ :=
  T.ofCoeff fun n => if ‖T.coeff x n‖ < θ then 0 else T.coeff x n
def den (b : T.B) : ℕ := (IsLocalization.Away.surj T.π b).choose
def num (b : T.B) : Γ := (IsLocalization.Away.surj T.π b).choose_spec.choose
def smallPart (θ : ℝ) (b : T.B) : T.B :=
  algebraMap Γ T.B (T.splitS θ (T.num b)) * IsLocalization.Away.invSelf T.π ^ T.den b
def bigPart (θ : ℝ) (b : T.B) : T.B :=
  algebraMap Γ T.B (T.splitB θ (T.num b)) * IsLocalization.Away.invSelf T.π ^ T.den b
end TeichLift
section Dominate
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
end Dominate
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
end TeichLift
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace TeichFrob
variable (F : T.TeichFrob)
end TeichFrob
end TeichLift
end GroundTheory.PAdicHodge


