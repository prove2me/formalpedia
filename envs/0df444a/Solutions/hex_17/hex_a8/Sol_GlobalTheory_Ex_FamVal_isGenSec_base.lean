-- Prove2me | solution 1 for GlobalTheory.Ex.FamVal.isGenSec_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:00:31.818374+00:00
-- url     : https://prove2.me/submissions/c2a88abc-279c-4a86-94f5-e094e826a574

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespond
import Theorems.hex_ce.hex_62.Thm_GlobalTheory_Ex_FamVal_sval_scale
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_a5.hex_ff.Thm_GlobalTheory_VVRank_sval_pullTo
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_79.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_ext_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.FamVal
open ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
  {N : NumD F} (ν : NumOf D F N) (z : Sp F)
omit ν z
namespace GlobalTheory.Ex.FamVal
theorem _root_.solution (P : PolAV (Sp R)) (t : H0 P.L 1)
    (ht : ∀ s : H0 P.L 1, ∃ r : R, ∀ j, s.f j = resTop _ (scal P.A.hom r) * t.f j) :
    IsGenSec P.A P.L 1 (T := baseOver (Sp R)) (VVRank.pullTo (φ' := fun _ : Fin 1 => (snd (baseOver (Sp R)) P.A).left)
      t (snd (baseOver (Sp R)) P.A).left fun _ => Category.comp_id _) := by
  intro s
  let i : P.A ⟶ baseOver (Sp R) ⊗ P.A := lift (Over.homMk P.A.hom (Category.comp_id _)) (𝟙 _)
  have w : (snd (baseOver (Sp R)) P.A).left ≫ P.A.hom = (fst (baseOver (Sp R)) P.A).left :=
    (Over.w (snd (baseOver (Sp R)) P.A)).trans ((Over.w (fst (baseOver (Sp R)) P.A)).symm.trans (Category.comp_id _))
  have hi : i.left ≫ (snd (baseOver (Sp R)) P.A).left = 𝟙 _ := congrArg (fun q : P.A ⟶ P.A => q.left) (lift_snd _ _)
  have hi' : snd (baseOver (Sp R)) P.A ≫ i = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.id_comp]
      exact Over.OverMorphism.ext w
    · rw [Category.assoc, lift_snd, Category.id_comp, Category.comp_id]
  obtain ⟨r, hr⟩ := ht (VVRank.pullTo (φ := fun _ : Fin 1 => (snd (baseOver (Sp R)) P.A).left) (φ' := fun _ => 𝟙 _)
    s i.left fun _ => hi)
  refine ⟨(Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r, fun j => ?_⟩
  refine sec_ext_val (s' := SecOps.secScale ((fst (baseOver (Sp R)) P.A).left.appTop.hom
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) (VVRank.pullTo
      (φ' := fun _ : Fin 1 => (snd (baseOver (Sp R)) P.A).left)
      t (snd (baseOver (Sp R)) P.A).left fun _ => Category.comp_id _)) P.isLB (fun y J hJ => ?_) j
  have e := sval_scale hr (snd (baseOver (Sp R)) P.A).left hJ
  replace e := (VVRank.sval_pullTo _ _ _ _ _ hJ).symm.trans e
  rw [← Over.comp_left, hi'] at e
  refine e.trans (Eq.trans ?_ (sval_scale (fun _ => rfl) _ hJ).symm)
  refine congrArg₂ (· * ·) ((gs_pull _ P.A.hom y ⊤ trivial _).trans (Eq.trans ?_ (gs_pull _ _ y ⊤ trivial _).symm))
    (Eq.trans ?_ (VVRank.sval_pullTo _ _ _ _ _ hJ).symm)
  · rw [w, Category.id_comp]
  · rw [Category.id_comp]
end GlobalTheory.Ex.FamVal
