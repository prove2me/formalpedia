-- Prove2me | solution 1 for GlobalTheory.Proof.cokernel_latticeMap_killed_by_prime_pow.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:32:23.116688+00:00
-- url     : https://prove2.me/submissions/14956fff-8091-45b1-9606-e3a60b2f3282

import Mathlib
import Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationBounds
import Definitions.hex_78.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPowKillsLatticeCokernelStatement
import Definitions.hex_64.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KillsCokerAllOfKillsCokerPhiModuleLatticeStatement
import Definitions.hex_b3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokernelLatticeMapKilledByPrimePow
import Theorems.hex_28.hex_09.Thm_GlobalTheory_T_breuilKisin_pow_kills_lattice_cokernel
import Theorems.hex_58.hex_4f.Thm_GlobalTheory_T_killsCoker_all_of_killsCoker_phiModuleLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.cokernel_latticeMap_killed_by_prime_pow
namespace GlobalTheory.Proof.cokernel_latticeMap_killed_by_prime_pow
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.RepresentationBounds.Stmt := by
  intro O K _ _ _ _ _ l e a _ _ _ _ hT ι κ _ _ _ _ Sig U N η H hB D₁ D₂ hD₁ hD₂ F hF
  haveI : FiniteDimensional ℚ_[l] K := hT.finite
  haveI : CompleteSpace K := FiniteDimensional.complete ℚ_[l] K
  exact GlobalTheory.T.killsCoker_all_of_killsCoker_phiModuleLattice O K l e a ι κ η H D₁ D₂ F _
    (GlobalTheory.T.breuilKisin_pow_kills_lattice_cokernel O K l e a ι κ η H D₁ D₂ F Sig U N hB hD₁.chars_subset hD₂ hF)
end GlobalTheory.Proof.cokernel_latticeMap_killed_by_prime_pow
