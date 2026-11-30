-- Prove2me | solution 1 for FoundationsRL.E2DStructured.dec_hull_eq_dec_sup
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:37:29.037122+00:00
-- url     : https://prove2.me/submissions/efb40561-1a9e-4904-9e00-4788fde4f518

import Mathlib
import Definitions.hex_d1.hex_c9.Def_FoundationsRL_E2DStructured_IsRewardClass
import Definitions.hex_73.hex_5d.Def_FoundationsRL_E2DStructured_HasFiniteGame
import Definitions.hex_b8.hex_e7.Def_FoundationsRL_E2DStructured_decHull
import Definitions.hex_a7.hex_07.Def_FoundationsRL_E2DStructured_decSup
import Theorems.hex_ac.hex_f6.Thm_FoundationsRL_E2DStructured_dec_le_decHull_of_finite_class
import Theorems.hex_08.hex_dc.Thm_FoundationsRL_E2DStructured_dec_le_decHull_of_finite_space

open MeasureTheory
open scoped ENNReal
open FoundationsRL.E2DStructured

theorem solution {D : Type*} [MeasurableSpace D] (F : Set (D → ℝ))
    (hF : IsRewardClass F) (hne : F.Nonempty) (hfin : HasFiniteGame F) (γ : ℝ) (hγ : 0 < γ) :
    decSup γ F = decHull γ F := by
  apply le_antisymm
  · refine iSup₂_le fun fhat hfhat => ?_
    rcases hfin with hD | ⟨hFfin, hbdd⟩
    · exact dec_le_decHull_of_finite_space F hF hne γ hγ fhat hfhat
    · exact dec_le_decHull_of_finite_class F hF hne hFfin hbdd γ hγ fhat hfhat
  · refine iSup₂_le fun g hg => ?_
    have hconv : Convex ℝ {f : D → ℝ | Measurable f} := by
      intro f hf g hg a b _ _ _
      exact ((hf.const_mul a).add (hg.const_mul b) : Measurable fun x => a * f x + b * g x)
    have hmeas : Measurable g :=
      convexHull_min (fun f hf => (hF f hf).1) hconv hg
    exact le_iSup₂ (f := fun (g : D → ℝ) (_ : Measurable g) => dec γ F g) g hmeas
