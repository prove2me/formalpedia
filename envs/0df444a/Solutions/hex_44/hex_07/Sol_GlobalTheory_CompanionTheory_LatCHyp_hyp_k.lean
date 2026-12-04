-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCHyp.hyp_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:02:07.375997+00:00
-- url     : https://prove2.me/submissions/deba9c69-6107-4eb1-ba7b-be2a4bf4da8e

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_85.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAdicCompleteOfEquiv
import Theorems.hex_96.hex_cf.Thm_GlobalTheory_CompanionTheory_LatCHyp_isAdicComplete_of_equiv
import Theorems.hex_7a.hex_93.Thm_GlobalTheory_CompanionTheory_LatCHyp_eQ_natCast
import Theorems.hex_80.hex_3c.Thm_GlobalTheory_CompanionTheory_LatCHyp_l_ne_zero
import Theorems.hex_df.hex_4e.Thm_GlobalTheory_CompanionTheory_LatCHyp_dvd_pow_l
import Theorems.hex_d4.hex_dd.Thm_GlobalTheory_CompanionTheory_LatCHyp_dvd_total_OC
import Theorems.hex_87.hex_b7.Thm_GlobalTheory_CompanionTheory_LatCHyp_unit_ainf
import Theorems.hex_35.hex_54.Thm_GlobalTheory_CompanionTheory_LatCHyp_nil_k
import Theorems.hex_ea.hex_de.Thm_GlobalTheory_CompanionTheory_LatCHyp_gr_k
import Theorems.hex_34.hex_2d.Thm_CrystallineSemistableComparison_RL_gr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCHyp
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.LatCHyp
theorem _root_.solution (l : ℕ) [Fact l.Prime] (k : ℕ) (hk : 1 ≤ k) : Lat.Hyp (Lat.fk l k) (xi0 l) l k := by
  have hl : eQ l (l : Ainf l ⧸ Ideal.span {xi0 l}) = (l : OC l) := eQ_natCast l l
  refine
    { one_le := hk
      nil := nil_k l k
      gr := fun i hi a b h => gr_k l k i hi a b h
      dom := (eQ l).toMulEquiv.isDomain _
      val := fun x y => ?_
      dv := fun x hx => ?_
      l0 := fun h => ?_
      cpl := ?_
      unit := unit_ainf l }
  · rcases dvd_total_OC l (eQ l x) (eQ l y) with h | h
    · exact Or.inl ((map_dvd_iff (eQ l)).1 h)
    · exact Or.inr ((map_dvd_iff (eQ l)).1 h)
  · obtain ⟨n, hn⟩ := dvd_pow_l l (x := eQ l x) ((map_ne_zero_iff _ (eQ l).injective).2 hx)
    refine ⟨n, (map_dvd_iff (eQ l)).1 ?_⟩
    rwa [map_pow, hl]
  · apply l_ne_zero l
    rw [← hl, h, map_zero]
  · refine isAdicComplete_of_equiv (eQ l) _ ?_
    rw [hl]
    exact IsPerfectoidField.isAdicComplete (K := ℂ_[l]) l
end GlobalTheory.CompanionTheory.LatCHyp
