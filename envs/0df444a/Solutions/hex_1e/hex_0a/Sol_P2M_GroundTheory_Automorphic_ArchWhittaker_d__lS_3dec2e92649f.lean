-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_ArchWhittaker_d__lS_3dec2e92649f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:41:23.498889+00:00
-- url     : https://prove2.me/submissions/a2050953-3597-4225-8b24-a03b37997f84

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Theorems.hex_b4.hex_f2.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_d__smul_left_bcb47516a174
import Theorems.hex_36.hex_46.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_d__sub_left_652ac4b1442b
import Theorems.hex_dc.hex_1d.Thm_GroundTheory_Automorphic_ArchWhittaker_lS_eq_two_lE_sub_lW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution (u : H) : dπ σ lS u = (2 : ℝ) • dπ σ lE u - dπ σ lW u := by
  rw [lS_eq_two_lE_sub_lW, dπ_sub_left, dπ_smul_left]
end GroundTheory.Automorphic.ArchWhittaker
