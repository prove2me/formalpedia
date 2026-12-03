-- Prove2me | Definitions.hex_af.hex_44.Def_GroundTheory_PAdicHodge_RobbaAnnulusBezout
-- name    : GroundTheory_PAdicHodge_RobbaAnnulusBezout
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T05:32:20.653873+00:00
-- url     : https://prove2.me/theorems/af441495-982d-5951-9f48-05fcee52c497
-- title:
--   Robba Annulus Bezout
-- statement:
--   Definitions and structural lemmas for Robba Annulus Bezout, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaAnnulusBezout.lean

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Definitions.hex_ec.hex_d1.Def_GroundTheory_PAdicHodge_RobbaPreparation
import Theorems.hex_44.hex_6a.Thm_GroundTheory_PAdicHodge_AnnulusRing_coeff_mul
import Theorems.hex_d2.hex_89.Thm_GroundTheory_PAdicHodge_Laurent_cmul_single_left
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_c6.hex_30.Thm_GroundTheory_PAdicHodge_Robba_coeff_mul
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open Filter Topology Laurent Polynomial
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
namespace AnnulusRing
variable {I : Set ℝ} [Fact (∃ ρ ∈ I, 0 < ρ)]
def Tinv : AnnulusRing K I := ⟨Pi.single (-1) 1, fun ρ _ _ => convergesAt_single (-1) 1 ρ⟩
theorem T_mul_Tinv : (T : AnnulusRing K I) * Tinv = 1 := by
  ext n
  simp only [coeff_mul, T, Tinv, cmul_single_left, coeff_one, Pi.single_apply, one_mul]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn, show n - 1 ≠ -1 by omega]
def unitT : (AnnulusRing K I)ˣ := ⟨T, Tinv, T_mul_Tinv, by rw [mul_comm]; exact T_mul_Tinv⟩
def _root_.GroundTheory.PAdicHodge.Laurent.polySeq (p : K[X]) : ℤ → K :=
  fun n => if 0 ≤ n then p.coeff n.toNat else 0
section Closed
variable {α β : ℝ} [Fact (∃ ρ ∈ Set.Icc α β, 0 < ρ)]
end Closed
end AnnulusRing
end GroundTheory.PAdicHodge


