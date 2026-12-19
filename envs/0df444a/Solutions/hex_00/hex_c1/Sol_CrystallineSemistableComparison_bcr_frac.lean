-- Prove2me | solution 1 for CrystallineSemistableComparison.bcr_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T01:14:17.64804+00:00
-- url     : https://prove2.me/submissions/6c6692b6-3435-498c-9729-62b4cb099e73

import Mathlib
import Definitions.hex_f5.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_CrBase
import Definitions.hex_c0.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_CrystallineSemistableComparison
import Theorems.hex_67.hex_6f.Thm_P2M_CrystallineSemistableComparison_fix_of__D_b031dc68b1c6
import Theorems.hex_e6.hex_e0.Thm_CrystallineSemistableComparison_bcr_eq
import Theorems.hex_e0.hex_ab.Thm_GroundTheory_PAdicHodge_ACris_exists_bCris_fixed
import Theorems.hex_b3.hex_83.Thm_GroundTheory_PAdicHodge_ACris_fracBCris_fixed
import Theorems.hex_8c.hex_72.Thm_GroundTheory_PAdicHodge_ACris_iotaB_mem_fracBCris
import Theorems.hex_87.hex_9b.Thm_GroundTheory_PAdicHodge_untilt_frobeniusEquiv_symm_epsilon_ne_one
import Theorems.hex_07.hex_7e.Thm_P2M_Formalism_BasicNotions_CmpTie_Compat__D_7a1f5880eda7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
local notation "ιB" => ACris.iotaB (untilt_epsilon (p := l)) untilt_frobeniusEquiv_symm_epsilon_ne_one
set_option maxHeartbeats 1600000
namespace CrystallineSemistableComparison
theorem _root_.solution [FiniteDimensional ℚ_[l] K] (x : BdR l) (hx : x ∈ Bcr l) (y : BdR l) (hy : y ∈ Bcr l) (w : BdR l)
    (hwy : w * y = x) (hy0 : y ≠ 0) (hw : ∀ g : K.fixingSubgroup, σD g.1 w = w) : w ∈ Bcr l := by
  rw [bcr_eq] at hx hy ⊢
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  have hwF : w ∈ ACris.fracBCris (untilt_epsilon (p := l)) untilt_frobeniusEquiv_symm_epsilon_ne_one := by
    rw [eq_div_of_mul_eq hy0 hwy]
    exact div_mem (ACris.iotaB_mem_fracBCris _ _ a) (ACris.iotaB_mem_fracBCris _ _ b)
  obtain ⟨k, hk, rfl⟩ := ACris.fracBCris_fixed (K := K) _ _ hwF (fix_of_σD hw)
  obtain ⟨c, -, hc⟩ := ACris.exists_bCris_fixed (K := K) (untilt_epsilon (p := l))
    untilt_frobeniusEquiv_symm_epsilon_ne_one hk
  exact ⟨c, hc⟩
end CrystallineSemistableComparison
