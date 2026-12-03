-- Prove2me | solution 1 for GlobalTheory.ConvFE.conv_famFE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:01:45.533272+00:00
-- url     : https://prove2.me/submissions/9b40b219-bb86-4ff6-9717-e40bf6452729

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SvalTwistOne
import Definitions.hex_b1.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuesNatural
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicSumRel
import Definitions.hex_fd.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConvTermFe
import Definitions.hex_48.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecRelationDescends
import Definitions.hex_04.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelationOfFiniteLevels
import Definitions.hex_1b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenT
import Definitions.hex_f7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalSecScale
import Theorems.hex_1b.hex_88.Thm_GlobalTheory_ConvFE_gs_scal
import Theorems.hex_71.hex_df.Thm_GlobalTheory_ConvFE_pullB_val
import Theorems.hex_53.hex_24.Thm_GlobalTheory_ConvFE_whisker_trT
import Theorems.hex_c9.hex_77.Thm_GlobalTheory_ConvFE_cst_unit
import Theorems.hex_f7.hex_35.Thm_GlobalTheory_ConvFE_form_delta
import Theorems.hex_03.hex_ee.Thm_GlobalTheory_ConvFE_noeth
import Theorems.hex_4a.hex_43.Thm_GlobalTheory_ConvFE_jac
import Theorems.hex_43.hex_22.Thm_GlobalTheory_ConvFE_term_rel
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_93.hex_43.Thm_GlobalTheory_UU_IntGen_main
import Theorems.hex_c6.hex_e8.Thm_GlobalTheory_UU_adicSum_rel
import Theorems.hex_ec.hex_3a.Thm_GlobalTheory_relation_of_finite_levels
import Theorems.hex_10.hex_66.Thm_GlobalTheory_sec_relation_descends
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.ConvFE
open ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.ConvFE
theorem _root_.solution : GlobalFnsSt → ∀ (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V], CDVR V → ∀ (D : DegPre V), D.TauBimult → ∀ (W : Type) [CommRing W] [IsLocalRing W] [Algebra V W], FinExt V W → ∀ (F : Type) [Field F] [Algebra (FractionRing V) F] (φ : TF (R := V) F ⟶ TA V W), Function.Injective φ.left.appTop.hom → ∀ (k l : ℕ) (f : ∀ α, SecBT D (TA V W) k α) (g : ∀ α, SecBT D (TA V W) l α) (h : ∀ α, SecBT D (TA V W) (k + l) α) (s : Raw D F k) (s' : Raw D F l) (s'' : Raw D F (k + l)) (a a' : Multiplicative D.X →* Wˣ), (∀ mu : D.X, a (Multiplicative.ofAdd (k • mu)) * a' (Multiplicative.ofAdd (l • mu)) = 1) → PullB D F φ k f s → PullB D F φ l g s' → PullB D F φ (k + l) h s'' → DegPre.FamFE D F k s → DegPre.FamFE D F l s' → ConvT (IsLocalRing.maximalIdeal V) (twist a f) (twist a' g) h → DegPre.FamFE D F (k + l) s'' := by
  intro hG V _ _ _ hV D hB W _ _ _ hW F _ _ φ hφ k l f g h s s' s'' a a' ha hf hg hh hs hs' hconv mu α u hu hc
  obtain ⟨u₀, r₁, r₂, hu₀, -, hr₂, hrel⟩ := GlobalTheory.UU.IntGen.main hG V D (TA V W) (k + l) α mu
  obtain ⟨p, hp, hS⟩ := hconv α
  obtain ⟨p', hp', hS'⟩ := hconv (α + (k + l) • mu)
  haveI := hV.1
  haveI := hW.1
  haveI := hW.2.2.2.1
  haveI := noeth V W
  haveI := D.P.isAb.smooth
  haveI := D.P.isAb.geomConnected
  haveI : IsAffine (TA V W).left := inferInstanceAs (IsAffine (Spec _))
  haveI : IsAffine (TF (R := V) F).left := inferInstanceAs (IsAffine (Spec _))
  have hcs : ∀ (z : (DegPre.BF D F).left) (c : V),
      gs (φ ▷ D.P.A).left z ⊤ (scal (TA V W ⊗ D.P.A).hom c) = cst (DegPre.BF D F).hom z c := fun z c => by
    rw [gs_scal, Over.w]
  have hu' : ∀ (z : (DegPre.BF D F).left) (J), Good D.P.L z J →
      cst (DegPre.BF D F).hom z r₂ * (val u (𝟙 _) z J).val =
        cst (DegPre.BF D F).hom z r₁ * (val u₀ (φ ▷ D.P.A).left z J).val := fun z J hJ => by
    have := hrel F φ u hu hc _ (𝟙 _) z J hJ
    rwa [gs_scal, gs_scal, Category.id_comp, Category.id_comp] at this
  have H := relation_of_finite_levels V (IsLocalRing.maximalIdeal V) (TA V W) D.P.A (jac V W) _ _ D.P.L D.P.isLB _ _ _
    _ _ _ _ _ _ (trT D (toUnit _ ≫ D.c mu)).left (h α) (h (α + (k + l) • mu)) u₀ (scal (TA V W ⊗ D.P.A).hom r₁)
    (scal (TA V W ⊗ D.P.A).hom r₂) hu₀ (form_delta _ _ _ _)
    (adicSum_rel V (IsLocalRing.maximalIdeal V) _ _ (trT D (toUnit _ ≫ D.c mu)) _ D.P.L _ _ _ _ _ _ _ _ _ u₀ _ _ _ _
      (Equiv.addRight (k • mu)) p p' _ _ hS hS' fun β =>
      sec_relation_descends _ D.P.A (TA V W) (TF (R := V) F) φ hφ _ _ D.P.L D.P.isLB _ _ _ _ _ _ _ _ _ _ (p β)
        (p' (β + k • mu)) u₀ _ _ hu₀ (form_delta _ _ _ _) fun z J hJ => by
          rw [hcs, hcs, term_rel hG hB hf hg hs hs' a a' mu α β (ha mu) (hp β) (hp' _) u hu hc z hJ, mul_left_comm,
            hu' z J hJ, mul_left_comm])
  refine (secRel_iff D.P.isLB _ _ _ _ _ _ _ _ _ u).2 fun z J hJ => ?_
  have e := H _ (φ ▷ D.P.A).left z J hJ
  rw [hcs, hcs, mul_left_comm, ← hu' z J hJ, mul_left_comm, ← Over.comp_left, whisker_trT, Over.comp_left] at e
  rw [pullB_val hh _ _ z hJ, pullB_val hh _ _ z hJ, Category.id_comp, Category.id_comp]
  exact (cst_unit hr₂ z).mul_left_cancel e
end GlobalTheory.ConvFE
