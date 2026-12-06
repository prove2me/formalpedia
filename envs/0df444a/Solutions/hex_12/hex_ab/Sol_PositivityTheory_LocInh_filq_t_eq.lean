-- Prove2me | solution 1 for PositivityTheory.LocInh.filq_t_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:25:40.696422+00:00
-- url     : https://prove2.me/submissions/f079f6b1-0833-42c3-a25c-a5bf8c7d76f7

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Theorems.hex_47.hex_c6.Thm_PositivityTheory_LocInh_filq_ker_eq
import Theorems.hex_8c.hex_0d.Thm_P2M_PositivityTheory_LocInh_filq__D____aa69f55ad8c2
import Theorems.hex_d7.hex_23.Thm_GroundTheory_PAdicHodge_logOnePlus_eq_mul
import Theorems.hex_b1.hex_28.Thm_GroundTheory_PAdicHodge_muBdR_eq
import Theorems.hex_b8.hex_c1.Thm_P2M_Formalism_BasicNotions_LocAinf___eq_8b20937612a8
import Theorems.hex_56.hex_64.Thm_PositivityTheory_LocInh_frob_ainfMap_teich


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
namespace PositivityTheory.LocInh
theorem _root_.solution (AI : LocAinf l P) : ∃ w : Per6.BdRp l,
    fontaineT (Per6.tiltMap l AI.ε) (untilt_ε AI) = Per6.aD l AI.ξ * w ∧
      Per6.θD l w = ((AI.ζ 1 : OC l) : ℂ_[l]) - 1 := by
  obtain ⟨u, hu, h⟩ := logOnePlus_eq_mul (muBdR_mem (untilt_ε AI))
  have e : muBdR l (Per6.tiltMap l AI.ε) = Per6.aD l AI.μ := by
    rw [muBdR_eq, ← frob_ainfMap_teich, LocAinf.μ, map_sub, map_one]
    rfl
  have hu1 : Per6.θD l u = 1 := by
    rw [← filq_ker_eq, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hu
    exact hu
  refine ⟨Per6.aD l AI.π₁ * u, ?_, ?_⟩
  · refine h.trans ?_
    rw [e, LocAinf.μ_eq, map_mul, mul_comm (Per6.aD l AI.π₁), mul_assoc]
  · rw [map_mul, hu1, mul_one, filq_θD_π₁]
end PositivityTheory.LocInh
