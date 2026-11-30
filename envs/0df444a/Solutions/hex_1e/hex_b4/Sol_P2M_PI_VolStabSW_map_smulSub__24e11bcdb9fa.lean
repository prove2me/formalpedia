-- Prove2me | solution 1 for P2M_PI_VolStabSW_map_smulSub__24e11bcdb9fa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:57:17.736824+00:00
-- url     : https://prove2.me/submissions/cdd6214e-4655-4855-84db-9f62edc0d54f

import Mathlib
import Definitions.hex_2b.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHL
import Definitions.hex_c7.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensVDx
import Definitions.hex_e2.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHH
import Theorems.hex_ff.hex_68.Thm_PI_VolStabSW_mem_smulSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.VolFromSW
  Matrix
namespace PI.VolStabSW
theorem _root_.solution {K V X : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup X]
    [Module K X] (D : V →+ X) (hDs : ∀ (t : K) w, D (t • w) = t • D w) (t : K)
    (L : AddSubgroup V) : (smulSub t L).map D = smulSub t (L.map D) := by
  ext z
  rw [AddSubgroup.mem_map, mem_smulSub]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨l, hl, rfl⟩ := (mem_smulSub _ _ _).1 hw
    exact ⟨D l, AddSubgroup.mem_map_of_mem _ hl, (hDs t l).symm⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨l, hl, rfl⟩ := AddSubgroup.mem_map.1 hq
    exact ⟨t • l, (mem_smulSub _ _ _).2 ⟨l, hl, rfl⟩, hDs t l⟩
end PI.VolStabSW
