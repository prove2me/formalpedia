-- Prove2me | solution 1 for PositivityTheory.LocInh.filq_exists_aD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:21:23.435818+00:00
-- url     : https://prove2.me/submissions/7321f590-00e9-4fa1-9466-cf0dfdf40849

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Theorems.hex_47.hex_c6.Thm_PositivityTheory_LocInh_filq_ker_eq
import Theorems.hex_8e.hex_d6.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_exists_toBDeRhamPlus_sub_mem
import Theorems.hex_f3.hex_29.Thm_PositivityTheory_LocInh_ainfMap_surjective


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
theorem _root_.solution (y : Per6.BdRp l) (n : ℕ) : ∃ (k : ℕ) (a : Ainf l),
    (l : Per6.BdRp l) ^ k * y - Per6.aD l a ∈ RingHom.ker (Per6.θD l) ^ n := by
  obtain ⟨b, hb⟩ := IsPerfectoidField.exists_toBDeRhamPlus_sub_mem (K := ℂ_[l]) (p := l) y n
  obtain ⟨k, c, hc⟩ := away_exists (toBDeRhamPlus ↥(normInteger ℂ_[l]) l)
    (wittToBDeRhamPlus ↥(normInteger ℂ_[l]) l) (fun _ => rfl) b
  obtain ⟨a, rfl⟩ := ainfMap_surjective c
  refine ⟨k, a, ?_⟩
  rw [map_natCast] at hc
  have e : Per6.aD l a = (l : Per6.BdRp l) ^ k * toBDeRhamPlus ↥(normInteger ℂ_[l]) l b := hc
  rw [e, ← mul_sub, filq_ker_eq]
  exact Ideal.mul_mem_left _ _ hb
end PositivityTheory.LocInh
