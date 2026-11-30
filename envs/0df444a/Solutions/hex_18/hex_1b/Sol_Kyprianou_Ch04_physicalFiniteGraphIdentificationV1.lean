-- Prove2me | solution 1 for Kyprianou.Ch04.physicalFiniteGraphIdentificationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:15:06.054686+00:00
-- url     : https://prove2.me/submissions/12ce518b-7158-45ba-a572-5158850704b0

import Theorems.hex_8d.hex_59.Thm_Kyprianou_Ch04_pathJumpMeasureCountV1
import Theorems.hex_30.hex_90.Thm_Kyprianou_Ch04_finitePhysicalWindowExactJumpAtomsV1
import Mathlib
import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
open MeasureTheory Filter Set
open scoped NNReal ENNReal Classical
set_option autoImplicit false
/-- A finite set of marked points matching exactly the physical jump graph determines the restricted path jump measure. -/
theorem solution {Ω : Type} (X L : NNReal → Ω → ℝ) (w : Ω)
    (hX : Measurable (fun t => X t w)) (hL : Measurable (fun t => L t w))
    (R : Set (ℝ × ℝ)) (hR : MeasurableSet R)
    (F : Finset (ℝ × ℝ))
    (hF : ∀ p, p ∈ F ↔ ∃ t : NNReal, 0 < t ∧ X t w ≠ L t w ∧
      ((t : ℝ), X t w - L t w) ∈ R ∧ p = ((t : ℝ), X t w - L t w)) :
    (Kyprianou.Ch04.pathJumpMeasure X L w).restrict R = ∑ p ∈ F, Measure.dirac p := by
  classical
  let j : NNReal → ℝ × ℝ := fun t => ((t : ℝ), X t w - L t w)
  let J : Set NNReal := {t | 0 < t ∧ X t w ≠ L t w ∧ j t ∈ R}
  have hJ : J.Finite := by
    apply (F.finite_toSet.image (fun p : ℝ × ℝ => p.1.toNNReal)).subset
    intro t ht
    refine ⟨j t,(hF (j t)).2 ⟨t,ht.1,ht.2.1,ht.2.2,rfl⟩,?_⟩
    simp [j]
  have hfin : Kyprianou.Ch04.pathJumpMeasure X L w R < ⊤ := by
    rw [Kyprianou.Ch04.pathJumpMeasureCountV1 X L w hX hL R hR]
    exact_mod_cast hJ.encard_lt_top
  obtain ⟨S,hS,hμ⟩ := Kyprianou.Ch04.finitePhysicalWindowExactJumpAtomsV1
    X L w hX hL R hR hfin
  have he : S.image j = F := by
    ext p
    rw [Finset.mem_image,hF]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,(hS t).mp ht |>.1,(hS t).mp ht |>.2.1,(hS t).mp ht |>.2.2,rfl⟩
    · rintro ⟨t,ht,hne,hr,rfl⟩
      exact ⟨t,(hS t).mpr ⟨ht,hne,hr⟩,rfl⟩
  rw [hμ,← he,Finset.sum_image]
  intro a ha b hb hab
  exact NNReal.coe_injective (congrArg Prod.fst hab)
