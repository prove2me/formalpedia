-- Prove2me | solution 1 for PalomarSnapshot.joint_average_continuation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:20:53.717119+00:00
-- url     : https://prove2.me/submissions/66688898-a9c2-404e-b3ba-8a49b1411120

import Definitions.hex_e2.hex_25.Def_Pochhammer
import Definitions.hex_fd.hex_23.Def_SeveralComplexVariables
import Definitions.hex_2d.hex_f1.Def_StdSimplexMeasure
import Definitions.hex_d5.hex_75.Def_Dirichlet
import Definitions.hex_1c.hex_bd.Def_Carlson
import Definitions.hex_66.hex_31.Def_PalomarSnapshot_Solution
import Theorems.hex_97.hex_ba.Thm_DirichletTransform_IsRegCarlsonContinuation_eq_native
import Theorems.hex_0b.hex_91.Thm_DirichletTransform_exists_joint_isRegCarlsonContinuation


set_option autoImplicit true
open Complex MeasureTheory Set
open scoped Classical Topology Matrix
noncomputable section
open PalomarSnapshot
variable {ι : Type*} [Fintype ι]
namespace PalomarSnapshot
theorem _root_.solution {D : Set ℂ} (hD : IsOpen D) (hconv : Convex ℝ D)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) :
    ∃ G : ((ι → ℂ) × (ι → ℂ)) → ℂ,
      AnalyticOnNhd ℂ G {p | Set.range p.2 ⊆ D} ∧
      ∀ z, Set.range z ⊆ D → ∀ b, (∀ i, 0 < (b i).re) → G (b, z) = average b z f := by
  obtain ⟨G, hG, hnative⟩ := DirichletTransform.exists_joint_isRegCarlsonContinuation hD hconv hf (ι := ι)
  exact ⟨G, hG, fun z hz b hb => (hnative z hz).eq_native hb⟩
end PalomarSnapshot
