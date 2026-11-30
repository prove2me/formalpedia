-- Prove2me | solution 1 for GlobalTheory.DeRham.isChern_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:52:40.676307+00:00
-- url     : https://prove2.me/submissions/9a98e8e0-599b-4c9a-b5fa-96093ddc4224

import Mathlib
import Definitions.hex_3b.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CrystallineConnectionFormCoboundaryZero
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Theorems.hex_ec.hex_2f.Thm_GlobalTheory_DeRham_evalAt_pull_g
import Theorems.hex_bb.hex_15.Thm_GlobalTheory_CatCoh_CoefMap_pullCohomologyTwo_class
import Theorems.hex_6b.hex_4a.Thm_GlobalTheory_CatCoh_CoefMap_pullCohomologyTwo_comp
import Theorems.hex_f6.hex_78.Thm_GlobalTheory_CatCoh_CoefMap_pullCohomologyTwo_eq_of_natTrans
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding epsScale
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.GrpTangent GlobalTheory.CatCoh GlobalTheory.Cris
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DeRham
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {I : Ideal R} {I' : Ideal R'}
  {I'' : Ideal R''} {S S' S'' : Scheme.{0}}
namespace GlobalTheory.DeRham
theorem _root_.solution {X X' : Scheme.{0}} {κ : DividedPowers I} {κ' : DividedPowers I'} {s : X ⟶ Sp R}
    {s' : X' ⟶ Sp R'} {σ : R →+* R'} {φ : X' ⟶ X} (m : IsMor κ s κ' s' σ φ) {L : LB X}
    {z : Cris.H2 κ s} (hz : IsChern κ s L z) : IsChern κ' s' (L.pull φ) (m.pull2 z) := by
  obtain ⟨i, hi, u, ℓ, h1, h2, h3⟩ := hz
  have hsm : ∀ T : (Cris.IsSmall κ' s' (L.pull φ).U).FullSubcategory,
      Cris.IsSmall κ s L.U (m.functor.obj T.obj) := by
    rintro ⟨T, j, hj⟩
    refine ⟨j PUnit.unit, fun p hp ↦ ?_⟩
    have hq : T.x p ∈ ⋂ k : PUnit.{1}, ⇑φ ⁻¹' (L.U (j k) : Set X) := hj hp
    exact Set.mem_iInter.1 hq PUnit.unit
  let F := ObjectProperty.lift (Cris.IsSmall κ s L.U)
    ((Cris.IsSmall κ' s' (L.pull φ).U).ι ⋙ m.functor) hsm
  let cm : CatCoh.CoefMap σ ((Cris.IsSmall κ s L.U).ι ⋙ Cris.O κ s)
      ((Cris.IsSmall κ' s' (L.pull φ).U).ι ⋙ Cris.O κ' s') :=
    { G := F
      α := fun T ↦ RingHom.id _
      naturality := fun _ _ ↦ rfl
      smul := fun T r b ↦ (Algebra.smul_def (A := T.obj.B) (σ r) b).symm }
  unfold Cris.IsChern
  refine ⟨fun T _ ↦ i (F.obj T), fun T p hp ↦ show T.obj.x p ∈ ⋂ k : PUnit.{1}, ⇑φ ⁻¹' (L.U (i (F.obj T)) : Set X) from
      Set.mem_iInter.2 fun _ ↦ hi (F.obj T) hp, fun T T' f ↦ u (F.obj T) (F.obj T') (F.map f),
    cm.pullbackTwoCocycle ℓ, fun T T' f ↦ ?_, fun T T' T'' f g ↦ ?_, ?_⟩
  · exact (h1 (F.obj T) (F.obj T') (F.map f)).trans
      (evalAt_pull_g L φ T'.obj.x (fun _ ↦ i (F.obj T')) (fun _ ↦ i (F.obj T)) _ _)
  · have h := h2 (F.obj T) (F.obj T') (F.obj T'') (F.map f) (F.map g)
    rw [← F.map_comp] at h
    exact h
  · have a1 := CatCoh.CoefMap.pullCohomologyTwo_comp m.coef
      (CatCoh.CoefMap.restrict (Cris.O κ' s') (Cris.IsSmall κ' s' (L.pull φ).U).ι) z
    have a2 := CatCoh.CoefMap.pullCohomologyTwo_comp
      (CatCoh.CoefMap.restrict (Cris.O κ s) (Cris.IsSmall κ s L.U).ι) cm z
    have a3 := CatCoh.CoefMap.pullCohomologyTwo_eq_of_natTrans
      (m.coef.comp (CatCoh.CoefMap.restrict (Cris.O κ' s') (Cris.IsSmall κ' s' (L.pull φ).U).ι))
      ((CatCoh.CoefMap.restrict (Cris.O κ s) (Cris.IsSmall κ s L.U).ι).comp cm)
      (𝟙 ((Cris.IsSmall κ' s' (L.pull φ).U).ι ⋙ m.functor)) (fun _ _ ↦ rfl) z
    rw [← CatCoh.CoefMap.pullCohomologyTwo_class, ← h3]
    exact a1.symm.trans (a3.trans a2)
end GlobalTheory.DeRham
