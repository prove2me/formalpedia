-- Prove2me | solution 1 for GlobalTheory.TauBalAdd.tauBal_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:16:10.758804+00:00
-- url     : https://prove2.me/submissions/b89bcc2d-dc1d-4223-976e-a3b6b0e963bb

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_32.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_XValuePf
import Definitions.hex_37.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBalAdd
import Theorems.hex_99.hex_af.Thm_GlobalTheory_TauBalAdd_ros_sum
import Theorems.hex_ca.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tauK_mul
import Theorems.hex_2b.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tauK_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_3e.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_ros
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TauBalAdd
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {Lr : RigLB A} (c : CubicalStr A Lr)
namespace GlobalTheory.TauBalAdd
theorem _root_.solution : GlobalFnsSt → ∀ (R : Type) [CommRing R] [IsDomain R] (D : DegPre R), D.TauBimult → ∀ (f g f' g' : D.P.A ⟶ D.P.A) [IsMonHom f] [IsMonHom g] [IsMonHom f'] [IsMonHom g'] (a b a' b' : D.X → D.X), (∀ y, D.c (a y) = D.c y ≫ f) → (∀ y, D.c (b y) = D.c y ≫ g) → (∀ y, D.c (a' y) = D.c y ≫ f') → (∀ y, D.c (b' y) = D.c y ≫ g') → RosatiAdj D.P.A D.P.L f g → RosatiAdj D.P.A D.P.L f' g' → D.TauBal f g a b → D.TauBal f' g' a' b' → D.TauBal (f * f') (g * g') (fun y => a y + a' y) (fun y => b y + b' y) := by
  intro hG R _ _ D hB f g f' g' _ _ _ _ a b a' b' ca cb ca' cb' hr hr' hT hT' w hw w₀ x x'
  obtain ⟨u, hu, h₀⟩ := exists_ros hG D.P.isAb D.P.isLB f g hr
  obtain ⟨u', hu', h₀'⟩ := exists_ros hG D.P.isAb D.P.isLB f' g' hr'
  refine corr_of_val D.P.isLB fun y J hJ => ?_
  have lin : ∀ (f : D.P.A ⟶ D.P.A) (a : D.X → D.X), (∀ y, D.c (a y) = D.c y ≫ f) →
      ∀ x, cP D (TK R) x ≫ f = cP D (TK R) (a x) := fun f a h x => by
    rw [cP, cP, h, Category.assoc]
  have C : IsCub (cubV D.cub (T := TK R) y J) := isCub_cubV D.cub hJ
  have key := ros_sum D.cub hG D.P.isAb f g f' g' u hu h₀ u' hu' h₀' w hw w₀ (T := TK R) hJ (cP D _ x) (cP D _ x')
  rw [lin f a ca, lin f' a' ca', lin g b cb, lin g' b' cb', C.s01, C.s12] at key
  have B := (val_mul hJ _ _ _).symm.trans (val_corr hJ (hT u hu h₀ x x') (𝟙 _))
  have B' := (val_mul hJ _ _ _).symm.trans (val_corr hJ (hT' u' hu' h₀' x x') (𝟙 _))
  rw [val_pull hJ, Category.id_comp] at B B'
  have B₀ : val (D.tau (a x) x') (𝟙 _) y J * val₂ u y J (cP D (TK R) x) (cP D (TK R) x') =
      val (D.tau x (b x')) (𝟙 _) y J := B
  have B₀' : val (D.tau (a' x) x') (𝟙 _) y J * val₂ u' y J (cP D (TK R) x) (cP D (TK R) x') =
      val (D.tau x (b' x')) (𝟙 _) y J := B'
  have M := tauK_mul hJ hB (a x) (a' x) x'
  have M' := tauK_mul hJ hB (b x') (b' x') x
  rw [tauK_symm hJ _ x, tauK_symm hJ _ x, tauK_symm hJ _ x] at M'
  rw [val_mul hJ, val_pull hJ, Category.id_comp]
  show val (D.tau (a x + a' x) x') (𝟙 _) y J * val₂ w y J (cP D (TK R) x) (cP D (TK R) x') =
      val (D.tau x (b x' + b' x')) (𝟙 _) y J
  have E := fun {p q : ((TK R).left.presheaf.stalk y)ˣ} (e : p = q) => congrArg Additive.ofMul e
  have k₁ := E key; have k₂ := E B₀; have k₃ := E B₀'; have k₄ := E M; have k₅ := E M'
  apply Additive.ofMul.injective
  simp only [ofMul_mul] at k₁ k₂ k₃ k₄ k₅ ⊢
  linear_combination (norm := abel) k₁ + k₂ + k₃ + k₄ - k₅
end GlobalTheory.TauBalAdd
