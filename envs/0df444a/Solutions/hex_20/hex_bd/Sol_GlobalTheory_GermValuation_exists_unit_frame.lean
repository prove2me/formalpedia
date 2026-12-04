-- Prove2me | solution 1 for GlobalTheory.GermValuation.exists_unit_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:32:48.789568+00:00
-- url     : https://prove2.me/submissions/c7297af8-8a08-4edf-990a-6e20fd399d38

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_75.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralExpansionsOfValuationGe
import Definitions.hex_79.hex_05.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionValueZero
import Definitions.hex_c9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsNilpotentOfMemKerJetTruncR
import Definitions.hex_ca.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ValSerGermFnVal
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_TopLePreimageWchart
import Definitions.hex_2b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValueAtZeroOfSectionValue
import Definitions.hex_d2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValueAtZeroLinearCombinationIntegralSections
import Theorems.hex_49.hex_dc.Thm_GlobalTheory_JetSer_fnVal_eq_fnValHom
import Theorems.hex_bc.hex_b0.Thm_GlobalTheory_JetSer_valSer_germ_fnVal
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_62.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_ext
import Theorems.hex_b1.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_mul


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GermValuation
namespace GlobalTheory.GermValuation
theorem _root_.solution {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
    (Lr : RigLB G) (j : Lr.L.ι) (e : Spec (CommRingCat.of R) ⟶ G.left) (he : e = eSec G) (hj : ⊤ ≤ e ⁻¹ᵁ Lr.L.U j) :
    ∃ u : Rˣ, ∀ (q : ℕ) (σ : H0 Lr.L q) (x : R), (∀ (Z : Scheme.{0}) (r : Z ⟶ Sp R) (z : Z) (J), Good Lr.L z J →
      sval σ (r ≫ eSec G) z J = cst r z x * (val (L := Lr.L) Lr.rig r z J ^ q).val) →
      JetSer.fnVal e (LB.wchart Lr.L (fun _ : Fin 1 => 𝟙 G.left) (fun _ => j)) (σ.f (fun _ => j)) = x * u.val ^ q := by
  subst he
  have h₁ : ⊤ ≤ (𝟙 (Spec (CommRingCat.of R))) ⁻¹ᵁ
      LB.wchart Lr.L (fun _ : PUnit.{1} => (eSec G : Spec (CommRingCat.of R) ⟶ G.left)) (fun _ => j) :=
    fun z hz => Set.mem_iInter.2 fun _ => hj hz
  have h₂ : ⊤ ≤ (eSec G : Spec (CommRingCat.of R) ⟶ G.left) ⁻¹ᵁ
      LB.wchart Lr.L (fun _ : Fin 1 => 𝟙 G.left) (fun _ => j) := fun z hz => Set.mem_iInter.2 fun _ => hj hz
  have hu : IsUnit (JetSer.fnVal (𝟙 (Spec (CommRingCat.of R))) _ (Lr.rig.s (fun _ => j)).val) :=
    (congrArg IsUnit (JetSer.fnVal_eq_fnValHom _ _ h₁ _)).mpr ((Units.isUnit _).map _)
  obtain ⟨u, hu⟩ := hu
  refine ⟨u, fun q σ x hx => H1.cst_ext fun z => ?_⟩
  obtain ⟨J, hJ, eJ⟩ := exists_good Lr.L Lr.isLB z
    (fun _ : PUnit.{1} => (eSec G : Spec (CommRingCat.of R) ⟶ G.left)) (fun _ => j) (fun _ _ _ => rfl)
    (fun _ => hj (show z ∈ (⊤ : (Spec (CommRingCat.of R)).Opens) from trivial))
  have eJ' : J (eSec G) = j := eJ PUnit.unit
  have H := hx _ (𝟙 _) z J hJ
  have hc : ∀ a : R, cst (𝟙 (Sp R)) z a = ((Spec (CommRingCat.of R)).presheaf.germ ⊤ z trivial).hom
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom a) := fun a => gs_eq _ z ⊤ trivial _
  have a₁ : sval σ (𝟙 (Sp R) ≫ eSec G) z J = cst (𝟙 (Sp R)) z
      (JetSer.fnVal (A := R) (eSec G) (LB.wchart Lr.L (fun _ : Fin 1 => 𝟙 G.left) (fun _ => j)) (σ.f (fun _ => j))) := by
    rw [Category.id_comp, hc]
    exact (sval_of σ _ z J (fun _ => j) (fun _ => (congrArg J (Category.comp_id _)).trans eJ')).trans
      (JetSer.valSer_germ_fnVal _ _ h₂ z _).symm
  have a₂ : (val (L := Lr.L) Lr.rig (𝟙 (Sp R)) z J).val = cst (𝟙 (Sp R)) z u.val := by
    rw [hc, hu]
    refine Eq.trans ?_ (JetSer.valSer_germ_fnVal _ _ h₁ z _).symm
    exact (congrArg Units.val (val_of (L := Lr.L) Lr.rig _ z J (fun _ => j)
      (fun _ => (congrArg J (Category.id_comp _)).trans eJ'))).trans
      (gs_unit _ z _ (h₁ (show z ∈ (⊤ : (Spec (CommRingCat.of R)).Opens) from trivial)) _).symm
  refine a₁.symm.trans (H.trans ?_)
  rw [Units.val_pow_eq_pow_val, a₂, H1.cst_mul, hc u.val, hc (u.val ^ q), map_pow, map_pow]
end GlobalTheory.GermValuation
