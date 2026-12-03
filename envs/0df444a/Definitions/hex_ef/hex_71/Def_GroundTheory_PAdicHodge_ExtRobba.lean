-- Prove2me | Definitions.hex_ef.hex_71.Def_GroundTheory_PAdicHodge_ExtRobba
-- name    : GroundTheory_PAdicHodge_ExtRobba
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T05:31:36.677508+00:00
-- url     : https://prove2.me/theorems/ef714df2-209c-57ec-afa8-26d9a72dbb9f
-- title:
--   Ext Robba
-- statement:
--   Definitions and structural lemmas for Ext Robba, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobba.lean

import Mathlib
import Definitions.hex_c2.hex_81.Def_GroundTheory_PAdicHodge_ExtRobbaLift
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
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
namespace ExtRobba
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (IsLocalRing.ResidueField (normInteger K)) p]
  [PerfectRing (IsLocalRing.ResidueField (normInteger K)) p]
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharP L p] [PerfectRing L p]
variable (ι : IsLocalRing.ResidueField (normInteger K) →+* L) {ϖ : normInteger K}
  (hϖ : Irreducible ϖ) (hι : ∀ a, ‖ι a‖ ≤ 1)
abbrev EDagger : Subring (gammaTeichLift p ι hϖ hι).B := (gammaTeichLift p ι hϖ hι).Edag
abbrev RobbaR (ρ0 : Set.Ioo (0 : ℝ) 1) := (gammaTeichLift p ι hϖ hι).RobbaExt ρ0
abbrev RobbaTildeL := (gammaTeichLift p ι hϖ hι).RobbaTilde
example : IsDomain (RobbaTildeL p ι hϖ hι) := inferInstance
example (ρ0 : Set.Ioo (0 : ℝ) 1) : IsDomain (RobbaR p ι hϖ hι ρ0) := inferInstance
def frobenius (σ : K →+* K) (hσn : ∀ x, ‖σ x‖ = ‖x‖) (a : ℕ)
    (hσr : ∀ x : K, ‖x‖ ≤ 1 → ‖σ x - x ^ p ^ a‖ < 1) :
    RobbaTildeL p ι hϖ hι ≃+* RobbaTildeL p ι hϖ hι :=
  (gammaTeichFrob p σ hσn a hσr hϖ ι hι).tildeEquiv
end ExtRobba
end GroundTheory.PAdicHodge


