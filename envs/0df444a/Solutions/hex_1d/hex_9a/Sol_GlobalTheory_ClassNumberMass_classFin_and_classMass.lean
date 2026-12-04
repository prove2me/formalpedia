-- Prove2me | solution 1 for GlobalTheory.ClassNumberMass.classFin_and_classMass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:48:47.233087+00:00
-- url     : https://prove2.me/submissions/06e31643-e82a-43bd-807b-88182ddcc9de

import Mathlib
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_c3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumInvCardStabEq
import Definitions.hex_cf.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeStabilizerDoubleCosetsClassRestMassStatement
import Definitions.hex_69.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassNumberFiniteAndGenusMass
import Theorems.hex_53.hex_5d.Thm_GlobalTheory_T_lattice_stabilizer_doubleCosets_classRest_mass
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_WeightedDoubleCoset_sum_inv_card_stab_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ClassNumberMass
namespace GlobalTheory.ClassNumberMass
theorem _root_.solution : ∀ D : D7, ClassFin D ∧ ClassMass D := by
  intro D
  refine ⟨fun W hW hsig => ?_, fun W hW hsig n g hcov hdisj => ?_⟩
  · obtain ⟨n, g, hcov, hdisj, _⟩ := GlobalTheory.T.lattice_stabilizer_doubleCosets_classRest_mass D W hW hsig
    exact ⟨n, g, hcov, hdisj⟩
  · obtain ⟨m, g', hcov', hdisj', hsum⟩ := GlobalTheory.T.lattice_stabilizer_doubleCosets_classRest_mass D W hW hsig
    rw [← hsum]
    exact GlobalTheory.WeightedDoubleCoset.sum_inv_card_stab_eq _ _ _ n m g g' hcov hdisj hcov' hdisj'
end GlobalTheory.ClassNumberMass
