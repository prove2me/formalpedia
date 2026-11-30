-- Prove2me | solution 1 for GlobalTheory.LN.Frames.exists_isFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:45:27.493842+00:00
-- url     : https://prove2.me/submissions/e00e814c-4659-4052-a137-2dca5871006f

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_a7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsStandardSmoothOfRelativeDimensionAwayJacobian
import Definitions.hex_cc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoAppTopOfIsPullbackOfSurjective
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Theorems.hex_d9.hex_99.Thm_GlobalTheory_LN_Frames_exists_chartFrame
import Theorems.hex_43.hex_70.Thm_GlobalTheory_LN_Frames_lin_of
import Theorems.hex_b9.hex_06.Thm_GlobalTheory_LN_Frames_basisAlong_of
import Theorems.hex_8c.hex_a1.Thm_GlobalTheory_LN_Frames_bijective_fst
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
open GlobalTheory.LN.Frames
variable {Z : Scheme.{0}} (G : Over Z) (A : LB Z) (N : ℕ)
namespace GlobalTheory.LN.Frames
theorem _root_.solution [IsProper G.hom] [Flat G.hom] [GeometricallyIntegral G.hom] (hA : A.IsLB) (i : A.ι)
    (hi : ∀ z, z ∈ A.U i) {R₁ : Type} [CommRing R₁] [IsDomain R₁] (x : Sp (FractionRing R₁) ⟶ Z) :
    ∃ e, IsChartFrame G A N (Over.mk x) i e ∧ IsFrame G (A.pull G.hom) N x (fun _ : Fin 1 => e) := by
  obtain ⟨e, he⟩ := exists_chartFrame G A N hA (Over.mk x) i (fun _ => hi _)
  refine ⟨e, he, fun V _ _ _ hV φ gam _ χ h => ?_⟩
  have := hV.1
  obtain ⟨e', he'⟩ := exists_chartFrame G A N hA (Over.mk χ) i (fun _ => hi _)
  obtain ⟨s, hs⟩ := exists_chartFrame G A N hA (Over.mk (jK V ≫ χ)) i (fun _ => hi _)
  have h1 : ∀ y, gs (fst (Over.mk (jK V ≫ χ)) G).left y ⊤ 1 =
      (gm (𝟙 _ ≫ (snd (Over.mk (jK V ≫ χ)) G).left ≫ G.hom) y _ (A.g i i) ^ N).val := fun y => by
    rw [gm_self hA _ y (hi _), one_pow, gs_eq _ y ⊤ trivial, map_one, map_one]; rfl
  exact ⟨fun _ => e', basisAlong_of G A N hA _ (fun _ => hi _) (bijective_fst G χ) he', fun _ => ⟨s,
    lin_of G A N hA _ (fun _ => hi _) (fun _ => hi _) he hs _ rfl _ h1,
    lin_of G A N hA _ (fun _ => hi _) (fun _ => hi _) he' hs _ rfl _ h1⟩⟩
end GlobalTheory.LN.Frames
