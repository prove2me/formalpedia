-- Prove2me | solution 1 for GlobalTheory.TupleGlue.exists_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:49:20.162081+00:00
-- url     : https://prove2.me/submissions/71a080e2-41a5-44b6-8e0b-c910c639f6e6

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOpenNonzeroLocusOfUniversallyClosed
import Definitions.hex_58.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLineBundleSectionsOfUnimodularTuples
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out
namespace GlobalTheory.TupleGlue
private theorem rr {X : Scheme.{0}} {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) (s : Γ(X, U)) :
    resG X h₂ (resG X h₁ s) = resG X (h₂.trans h₁) s := by
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Functor.map_comp]
  rfl
variable {X : Scheme.{0}} {N : X.Opens} {J : Type}
private theorem isUnit_res (s : Γ(X, N)) {W : X.Opens} (h : W ≤ X.basicOpen s) :
    IsUnit (resG X (h.trans (X.basicOpen_le s)) s) := by
  have hu : IsUnit (resG X (X.basicOpen_le s) s) := X.toRingedSpace.isUnit_res_basicOpen s
  have := hu.map (resG X h)
  rwa [rr] at this
end GlobalTheory.TupleGlue
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.TupleGlue
variable {X : Scheme.{0}} {N : X.Opens} {J : Type}
namespace GlobalTheory.TupleGlue
theorem _root_.solution (u v : J → Γ(X, N)) (hv : N ≤ ⨆ i, X.basicOpen (v i))
    (h : ∀ i j, u i * v j = u j * v i) : ∃ r : Γ(X, N), ∀ j, u j = r * v j := by
  have hq : ∀ i, ∃ q : Γ(X, X.basicOpen (v i)), resG X (X.basicOpen_le (v i)) (u i) =
      q * resG X (X.basicOpen_le (v i)) (v i) := fun i =>
    ⟨resG X (X.basicOpen_le (v i)) (u i) * ↑(isUnit_res (v i) le_rfl).unit⁻¹, by
      rw [_root_.mul_assoc, IsUnit.val_inv_mul, _root_.mul_one]⟩
  choose q hq using hq
  have hcomp : TopCat.Presheaf.IsCompatible X.sheaf.1 (fun i => X.basicOpen (v i)) q := by
    intro i j
    change resG X (inf_le_left : X.basicOpen (v i) ⊓ X.basicOpen (v j) ≤ _) (q i) =
      resG X (inf_le_right : X.basicOpen (v i) ⊓ X.basicOpen (v j) ≤ _) (q j)
    have e1 := congrArg (resG X (inf_le_left : X.basicOpen (v i) ⊓ X.basicOpen (v j) ≤ _)) (hq i)
    have e2 := congrArg (resG X (inf_le_right : X.basicOpen (v i) ⊓ X.basicOpen (v j) ≤ _)) (hq j)
    rw [map_mul, rr, rr] at e1 e2
    have e3 := congrArg (resG X ((inf_le_left : X.basicOpen (v i) ⊓ X.basicOpen (v j) ≤ _).trans
      (X.basicOpen_le (v i)))) (h i j)
    rw [map_mul, map_mul, e1, e2] at e3
    have ui := isUnit_res (v i) (inf_le_left : X.basicOpen (v i) ⊓ X.basicOpen (v j) ≤ _)
    have uj := isUnit_res (v j) (inf_le_right : X.basicOpen (v i) ⊓ X.basicOpen (v j) ≤ _)
    apply (ui.mul uj).mul_right_cancel
    linear_combination e3
  obtain ⟨r₀, hr, -⟩ := X.sheaf.existsUnique_gluing' (fun i => X.basicOpen (v i)) N
    (fun i => homOfLE (X.basicOpen_le _)) hv q hcomp
  let r : Γ(X, N) := r₀
  refine ⟨r, fun j => ?_⟩
  refine X.sheaf.eq_of_locally_eq' (fun i => X.basicOpen (v i)) N
    (fun i => homOfLE (X.basicOpen_le _)) hv (u j) (r * v j) fun i => ?_
  change resG X (X.basicOpen_le (v i)) (u j) = resG X (X.basicOpen_le (v i)) (r * v j)
  have hri : resG X (X.basicOpen_le (v i)) r = q i := hr i
  rw [map_mul, hri]
  apply (isUnit_res (v i) le_rfl).mul_right_cancel
  have e3 := congrArg (resG X (X.basicOpen_le (v i))) (h i j)
  rw [map_mul, map_mul, hq i] at e3
  linear_combination -e3
end GlobalTheory.TupleGlue
