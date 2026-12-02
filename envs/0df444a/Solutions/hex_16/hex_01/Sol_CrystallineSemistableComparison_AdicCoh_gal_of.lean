-- Prove2me | solution 1 for CrystallineSemistableComparison.AdicCoh.gal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:40:06.295322+00:00
-- url     : https://prove2.me/submissions/ba4a481c-f1e7-45bd-9c33-f1636221acc5

import Mathlib
import Definitions.hex_d4.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_GenBaseChange
import Definitions.hex_08.hex_73.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_GsmulZero
import Definitions.hex_df.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowMonoTors
import Definitions.hex_a2.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtProps
import Definitions.hex_7a.hex_74.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_DualOf
import Theorems.hex_d8.hex_d5.Thm_CrystallineSemistableComparison_AdicCoh_gal_step
import Theorems.hex_11.hex_6c.Thm_CrystallineSemistableComparison_AdicCoh_gen_baseChange
import Theorems.hex_8e.hex_cb.Thm_CrystallineSemistableComparison_AdicCoh_gen_smul_zero
import Theorems.hex_f3.hex_17.Thm_CrystallineSemistableComparison_AdicCoh_pull_gal_inj
import Theorems.hex_0e.hex_7b.Thm_CrystallineSemistableComparison_AdicCoh_toV_smul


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
    (j : ∀ s, Y s ⟶ GlobalTheory.Et.geom (PadicAlgCl l) M.q) (hj : IsSum j) (hint : ∀ s, IsIntegral (Y s))
    (hperm : ∀ σ : K.fixingSubgroup, ∃ (π : Equiv.Perm (Fin r)) (θ : ∀ s, Y s ≅ Y (π s)),
      ∀ s, j s ≫ GlobalTheory.Et.galMap (PadicAlgCl l) M.q (IntermediateField.fixingSubgroupEquiv K σ) = (θ s).hom ≫ j (π s))
    (htrans : ∀ s s', ∃ (σ : K.fixingSubgroup) (θ : Y s ⟶ Y s'),
      j s ≫ GlobalTheory.Et.galMap (PadicAlgCl l) M.q (IntermediateField.fixingSubgroupEquiv K σ) = θ ≫ j s')
    (n : ℕ) (gen : ∀ s, Hl l (sch.obj (Y s)) (n : ℤ) 0) (hgen : ∀ s x, ∃ c : ℤ_[l], x = c • gen s) (s s' : Fin r) :
    ∃ (σ : K.fixingSubgroup) (z : ℚ_[l]), z ≠ 0 ∧
      M.act n σ (M.toV n (extS l hI j hj _ 0 s (gen s))) = z • M.toV n (extS l hI j hj _ 0 s' (gen s')) := by
  obtain ⟨σ, c, hc⟩ := gal_step hI M j hj hint hperm htrans n gen hgen s s'
  obtain ⟨σ2, c2, hc2⟩ := gal_step hI M j hj hint hperm htrans n gen hgen s' s
  have hact : ∀ (τ : K.fixingSubgroup) (x : M.T n), M.act n τ (M.toV n x) =
      M.toV n (pullHl l (sch.map (GlobalTheory.Et.galMap (PadicAlgCl l) M.q (IntermediateField.fixingSubgroupEquiv K τ))) n 0 x) :=
    fun τ x => gen_baseChange (N := Hl l M.spc n 0) _ x
  by_cases h0 : c = 0
  · have es : extS l hI j hj _ 0 s (gen s) = 0 := pull_gal_inj M n _ _ (by rw [hc, h0]; exact zero_smul _ _)
    have es' : extS l hI j hj _ 0 s' (gen s') = 0 := pull_gal_inj M n _ _ (by rw [hc2, es]; exact gen_smul_zero _)
    refine ⟨σ, 1, one_ne_zero, ?_⟩
    rw [hact, hc, h0, es', one_smul]
    exact congrArg (M.toV n) (zero_smul _ _)
  · refine ⟨σ, algebraMap ℤ_[l] ℚ_[l] c, ?_, ?_⟩
    · exact (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[l] ℚ_[l])).2 h0
    · rw [hact, hc, toV_smul]
end CrystallineSemistableComparison.AdicCoh
