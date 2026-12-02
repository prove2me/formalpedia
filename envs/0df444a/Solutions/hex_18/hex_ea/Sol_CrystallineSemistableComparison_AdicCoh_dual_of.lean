-- Prove2me | solution 1 for CrystallineSemistableComparison.AdicCoh.dual_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:42:46.733149+00:00
-- url     : https://prove2.me/submissions/5093de78-6b2c-4d43-9e42-7b27618e0974

import Mathlib
import Definitions.hex_d4.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_GenBaseChange
import Definitions.hex_08.hex_73.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_GsmulZero
import Definitions.hex_df.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowMonoTors
import Definitions.hex_a2.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtProps
import Definitions.hex_7a.hex_74.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_DualOf
import Theorems.hex_16.hex_01.Thm_CrystallineSemistableComparison_AdicCoh_gal_of
import Theorems.hex_e2.hex_d9.Thm_CrystallineSemistableComparison_AdicCoh_dual_span
import Theorems.hex_1e.hex_86.Thm_CrystallineSemistableComparison_AdicCoh_gen_span
import Theorems.hex_4d.hex_ab.Thm_CrystallineSemistableComparison_AdicCoh_hl_cyclic
import Theorems.hex_c7.hex_77.Thm_CrystallineSemistableComparison_AdicCoh_hl_vanish
import Theorems.hex_40.hex_1a.Thm_CrystallineSemistableComparison_AdicCoh_sum_inj
import Theorems.hex_3c.hex_d9.Thm_CrystallineSemistableComparison_AdicGeo_comp_str
import Theorems.hex_65.hex_2d.Thm_CrystallineSemistableComparison_Adic_tmul_surj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicCoh
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.AdicCoh
theorem _root_.solution (hI : ZIn) (M : Model l K) (hM : M.Good) (d : ℕ) (hc : M.Conn d) (hg : M.Geo) : M.Dual d := by
  obtain ⟨r, Y, j, hj, hint, hperm, htrans⟩ := hg
  refine ⟨fun i hi => ?_, fun i j' hij => ?_⟩
  · have hs : ∀ x : M.T i, x = 0 := fun x => sum_inj l hI j hj i 0 x fun s => by
      have := hint s
      have := (AdicGeo.comp_str hM hc j hj s).1
      have := (AdicGeo.comp_str hM hc j hj s).2
      exact (hl_vanish l hI (j s ≫ AdicGeo.str M) d (i : ℤ) (by exact_mod_cast hi)).elim _ _
    refine ⟨fun v w => ?_⟩
    obtain ⟨c, x, rfl⟩ := Adic.tmul_surj v
    obtain ⟨c', x', rfl⟩ := Adic.tmul_surj w
    rw [hs x, hs x', tmul_zero, tmul_zero]
  · have hgen : ∀ s, ∃ g : Hl l (sch.obj (Y s)) ((i + j' : ℕ) : ℤ) 0, ∀ x, ∃ c : ℤ_[l], x = c • g := fun s => by
      have := hint s
      have := (AdicGeo.comp_str hM hc j hj s).1
      have := (AdicGeo.comp_str hM hc j hj s).2
      exact hl_cyclic l hI (j s ≫ AdicGeo.str M) d _ (by push_cast; exact_mod_cast hij)
    choose gen hgen using hgen
    exact ⟨r, fun s => M.toV (i + j') (extS l hI j hj _ 0 s (gen s)), gen_span hI M j hj _ gen hgen,
      fun s s' => gal_of hI M j hj hint hperm htrans _ gen hgen s s',
      dual_span hI M hM d hc j hj hint i j' hij gen hgen⟩
end CrystallineSemistableComparison.AdicCoh
