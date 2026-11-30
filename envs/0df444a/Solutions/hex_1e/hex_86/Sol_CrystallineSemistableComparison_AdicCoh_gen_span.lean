-- Prove2me | solution 1 for CrystallineSemistableComparison.AdicCoh.gen_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:03:24.482858+00:00
-- url     : https://prove2.me/submissions/c422bf74-bb10-47d8-817b-f232aa0279a5

import Mathlib
import Definitions.hex_45.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_TmulEqSmulToV
import Definitions.hex_d4.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_GenBaseChange
import Theorems.hex_ca.hex_b3.Thm_CrystallineSemistableComparison_AdicCoh_gen_tmul_smul2
import Theorems.hex_a6.hex_9a.Thm_CrystallineSemistableComparison_AdicCoh_gen_sum_smul
import Theorems.hex_8e.hex_8a.Thm_CrystallineSemistableComparison_AdicCoh_extS_ne
import Theorems.hex_d2.hex_e0.Thm_CrystallineSemistableComparison_AdicCoh_extS_self
import Theorems.hex_66.hex_49.Thm_CrystallineSemistableComparison_AdicCoh_sum_eq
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
theorem _root_.solution (hI : ZIn) (M : Model l K) {r : ℕ} {Y : Fin r → Scheme.{0}}
    (j : ∀ s, Y s ⟶ GlobalTheory.Et.geom (PadicAlgCl l) M.q) (hj : IsSum j) (n : ℕ) (gen : ∀ s, Hl l (sch.obj (Y s)) (n : ℤ) 0)
    (hgen : ∀ s x, ∃ c : ℤ_[l], x = c • gen s) :
    Submodule.span ℚ_[l] (Set.range fun s => M.toV n (extS l hI j hj _ 0 s (gen s))) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨c, x, rfl⟩ := Adic.tmul_surj v
  choose a ha using fun s => hgen s (pullHl l (sch.map (j s)) n 0 x)
  have hx : x = ∑ s, a s • extS l hI j hj _ 0 s (gen s) := by
    refine sum_eq l hI j hj _ 0 _ _ fun t => ?_
    rw [ha t]
    exact (gen_sum_smul a _ _ t _ (extS_self l hI j hj _ 0 t (gen t))
      (fun s hs => extS_ne l hI j hj _ 0 s (gen s) (Ne.symm hs))).symm
  rw [hx, tmul_sum]
  refine Submodule.sum_mem _ fun s _ => ?_
  rw [gen_tmul_smul2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
end CrystallineSemistableComparison.AdicCoh
