-- Prove2me | Definitions.hex_be.hex_44.Def_GroundTheory_PAdicHodge_RobbaDivisor
-- name    : GroundTheory_PAdicHodge_RobbaDivisor
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T09:38:18.384457+00:00
-- url     : https://prove2.me/theorems/be44f751-9adc-578f-9b9d-98a264c45994
-- title:
--   Robba Divisor
-- statement:
--   Definitions and structural lemmas for Robba Divisor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivisor.lean

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
import Definitions.hex_b7.hex_1a.Def_GroundTheory_PAdicHodge_RobbaMittagLeffler
import Theorems.hex_dd.hex_96.Thm_GroundTheory_PAdicHodge_AnnulusRing_isUnit_of_lowIndex_eq_highIndex
import Theorems.hex_eb.hex_d8.Thm_GroundTheory_PAdicHodge_AnnulusRing_lowIndex_eq_highIndex_of_isUnit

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
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
namespace Laurent
def IsUnitOn (a : ℤ → K) (α β : ℝ) : Prop :=
  (∀ ρ ∈ Set.Icc α β, ConvergesAt a ρ) ∧ a ≠ 0 ∧ lowIndex a α = highIndex a β
variable {a b : ℤ → K} {r s : ℝ}
theorem isUnitOn_iff [Fact (∃ ρ ∈ Set.Icc r s, 0 < ρ)] (hr : 0 < r)
    (h : ∀ ρ ∈ Set.Icc r s, 0 < ρ → ConvergesAt a ρ) :
    IsUnitOn a r s ↔ IsUnit (⟨a, h⟩ : AnnulusRing K (Set.Icc r s)) := by
  constructor
  · rintro ⟨-, ha, he⟩
    exact AnnulusRing.isUnit_of_lowIndex_eq_highIndex hr _ (fun e => ha (congrArg AnnulusRing.coeff e)) he
  · intro hu
    refine ⟨fun ρ hρ => h ρ hρ (hr.trans_le hρ.1), fun e => ?_,
      AnnulusRing.lowIndex_eq_highIndex_of_isUnit hr hu⟩
    have : (⟨a, h⟩ : AnnulusRing K (Set.Icc r s)) = 0 := AnnulusRing.ext e
    rw [this] at hu
    exact not_isUnit_zero hu
theorem IsUnitOn.cmul (hr : 0 < r) (hrs : r ≤ s) (ha : IsUnitOn a r s) (hb : IsUnitOn b r s) :
    IsUnitOn (Laurent.cmul a b) r s := by
  haveI : Fact (∃ ρ ∈ Set.Icc r s, 0 < ρ) := ⟨⟨r, ⟨le_rfl, hrs⟩, hr⟩⟩
  have ha' := (isUnitOn_iff hr fun ρ hρ _ => ha.1 ρ hρ).1 ha
  have hb' := (isUnitOn_iff hr fun ρ hρ _ => hb.1 ρ hρ).1 hb
  exact (isUnitOn_iff hr fun ρ hρ h0 => (ha.1 ρ hρ).cmul h0 (hb.1 ρ hρ)).2 (ha'.mul hb')
section Step
end Step
section Main
end Main
end Laurent
end GroundTheory.PAdicHodge


