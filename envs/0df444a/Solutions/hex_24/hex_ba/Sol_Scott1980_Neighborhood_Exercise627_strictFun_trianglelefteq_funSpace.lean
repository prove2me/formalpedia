-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise627.strictFun_trianglelefteq_funSpace
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:46:21.311143+00:00
-- url     : https://prove2.me/submissions/f62cf544-31d8-4295-9d1c-214f051c07b6

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_1c.hex_af.Def_Scott1980_Neighborhood_Exercise627
import Theorems.hex_bb.hex_97.Thm_Scott1980_Neighborhood_ApproximableMap_ext
import Theorems.hex_0a.hex_bd.Thm_Scott1980_Neighborhood_ApproximableMap_ext_of_toElementMap
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_4d.hex_5d.Thm_Scott1980_Neighborhood_trianglelefteq_of_projectionPair
import Theorems.hex_b4.hex_a8.Thm_Scott1980_Neighborhood_Exercise627_inclMap_comp_strctMap_le
import Theorems.hex_4b.hex_0f.Thm_Scott1980_Neighborhood_Exercise627_toElementMap_strctMap
import Theorems.hex_8d.hex_10.Thm_Scott1980_Neighborhood_Exercise627_toElementMap_inclMap
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise627
variable {D₀ D₁ : NeighborhoodSystem Str}
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem solution (V₀ : NeighborhoodSystem α) (V₁ : NeighborhoodSystem β) :
    strictFun V₀ V₁ ⊴ funSpace V₀ V₁ := by
  have hji : (strctMap (V₀ := V₀) (V₁ := V₁)).comp inclMap = idMap (strictFun V₀ V₁) := by
    apply ext_of_toElementMap
    intro φ
    rw [toElementMap_comp, toElementMap_idMap, toElementMap_inclMap, toElementMap_strctMap]
    unfold strct incl
    have h1 : toApproxMap (toFilter (toStrictMap φ).1) = (toStrictMap φ).1 :=
      (funSpaceEquiv V₀ V₁).apply_symm_apply (toStrictMap φ).1
    rw [h1]
    have h2 : strictify (toStrictMap φ).1 = toStrictMap φ := by
      apply Subtype.ext
      apply ApproximableMap.ext
      intro X Y
      constructor
      · intro h; exact h.1
      · intro h; exact ⟨h, fun hX => (toStrictMap φ).2 (hX ▸ h)⟩
    rw [h2]
    exact (strictFunEquiv V₀ V₁).symm_apply_apply φ
  exact trianglelefteq_of_projectionPair inclMap strctMap hji inclMap_comp_strctMap_le
