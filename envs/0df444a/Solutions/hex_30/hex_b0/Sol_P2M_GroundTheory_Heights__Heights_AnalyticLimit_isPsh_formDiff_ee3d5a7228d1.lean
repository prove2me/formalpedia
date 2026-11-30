-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_formDiff_ee3d5a7228d1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:37:59.895452+00:00
-- url     : https://prove2.me/submissions/6d4d939a-df3f-40aa-9cf5-5aaf3178a70a

import Mathlib
import Definitions.hex_f3.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_UIObjects
import Definitions.hex_2b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergyStep
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_80.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassStepB
import Theorems.hex_4c.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_two_le_top_gms_769ff39071f4
import Theorems.hex_c0.hex_31.Thm_ReciprocityTheory_AnForm_M_contDiffAt_of_isPotential
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_90.hex_38.Thm_ReciprocityTheory_AnForm_continuousOn_levi
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open scoped ContDiff
open ReciprocityTheory.AnForm (levi levi_add_smul levi_zero continuousOn_levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh isPotential_ofFun)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell)
noncomputable section
variable {e : ℕ} {W : Type} [TopologicalSpace W] {A : FinHolAtlas e W}
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution {Om th : LocPot W} (hO : IsPotential A Om) (hth : IsPotential A th)
    (hle : LeviLe A Set.univ 1 th 1 Om) : IsPsh A (formDiff Om th) := by
  intro x j y hy w
  have h1 := (ReciprocityTheory.AnForm.M.contDiffAt_of_isPotential A Om hO x j
    ⟨hy.1, hy.2.1⟩).of_le two_le_top_gms
  have h2 := (ReciprocityTheory.AnForm.M.contDiffAt_of_isPotential A th hth x j
    ⟨hy.1, hy.2.2⟩).of_le two_le_top_gms
  have hl := levi_add_smul (-1) h1 h2 w
  have hle' := hle x j y ⟨hy.1, ⟨Set.mem_univ _, hy.2.2⟩, hy.2.1⟩ w
  have heq : (formDiff Om th).φ x ∘ (A.chart j).symm =
      fun z => (Om.φ x ∘ (A.chart j).symm) z + (-1) * (th.φ x ∘ (A.chart j).symm) z := rfl
  rw [heq, hl]
  linarith
end GroundTheory.Heights₂.Heights.AnalyticLimit
