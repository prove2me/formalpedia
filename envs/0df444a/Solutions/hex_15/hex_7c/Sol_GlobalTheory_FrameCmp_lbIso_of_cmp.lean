-- Prove2me | solution 1 for GlobalTheory.FrameCmp.lbIso_of_cmp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:18:44.521876+00:00
-- url     : https://prove2.me/submissions/7592c568-bf09-470c-a35e-a0a4c4b273e3

import Mathlib
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_4d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoOfAmpleDeterminantFrames
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_b1.hex_2b.Thm_GlobalTheory_FrameCmp_Cmp_card_eq
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_05.hex_95.Thm_GlobalTheory_FrameCmp_TraitCmp_field
import Theorems.hex_e9.hex_07.Thm_GlobalTheory_FrameCmp_TraitCmp_exists_unit
import Theorems.hex_e9.hex_bf.Thm_GlobalTheory_FrameCmp_unit_ext_genPt
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_FrameCmp_GeoCmp_field
import Theorems.hex_72.hex_10.Thm_GlobalTheory_FrameCmp_GeoCmp_card_eq
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_FrameCmp_GeoCmp_exists_unit
import Theorems.hex_e5.hex_de.Thm_GlobalTheory_FrameCmp_det_square
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.FrameCmp
variable {Z : Scheme.{0}} (P : Probes Z)
variable {P} {R R' : Type} [CommRing R] [CommRing R'] {l m n : ℕ}
variable {x : Sp R ⟶ Z} {b : Fin n → P.F} {b' : Fin m → P.F} {b'' : Fin l → P.F}
variable {Z : Scheme.{0}} {P : Probes Z} {n m : ℕ}
variable [IsLocallyNoetherian Z] (hZ : Geo.Tor.IsNormalScheme Z) (z : Z ⟶ Sp ℤ) [Flat z]
include hZ
include z
namespace GlobalTheory.FrameCmp
theorem _root_.solution {Z₁ Z₂ : Scheme.{0}} {A₁ : LB Z₁} {A₂ : LB Z₂} (h₁ : A₁.IsLB) (h₂ : A₂.IsLB) (f₁ : Z ⟶ Z₁) (f₂ : Z ⟶ Z₂)
    (r s : ℤ) (θ₁ : A₁.ι → Fin 1 → P.F) (v₁ : A₁.ι → Fin n → P.F) (θ₂ : A₂.ι → Fin 1 → P.F) (v₂ : A₂.ι → Fin m → P.F)
    (hc : ∀ i j (V : Z.Opens), (∀ q ∈ V, f₁ q ∈ A₁.U i) → (∀ q ∈ V, f₂ q ∈ A₂.U j) →
      GeoCmp V (θ₁ i) (θ₂ j) ∧ GeoCmp V (v₁ i) (v₂ j))
    (t₁ : Tr A₁ f₁ r s θ₁ v₁) (t₂ : Tr A₂ f₂ r s θ₂ v₂) : LBIso (A₁.pull f₁) (A₂.pull f₂) := by
  rcases isEmpty_or_nonempty Z with hE | ⟨⟨p₀⟩⟩
  · exact ⟨⟨fun _ => 1⟩, fun i j => unit_ext fun x _ => isEmptyElim x⟩
  obtain rfl : n = m := by
    obtain ⟨i, hi⟩ := exists_chart h₁ (f₁ p₀)
    obtain ⟨j, hj⟩ := exists_chart h₂ (f₂ p₀)
    exact (hc i j (f₁ ⁻¹ᵁ A₁.U i ⊓ f₂ ⁻¹ᵁ A₂.U j) (fun _ h => h.1) (fun _ h => h.2)).2.card_eq hZ z (p := p₀) ⟨hi, hj⟩
  have hc' := fun p : (PUnit → A₂.ι) × (PUnit → A₁.ι) => hc (p.2 PUnit.unit) (p.1 PUnit.unit)
    ((A₂.pull f₂).U p.1 ⊓ (A₁.pull f₁).U p.2) (fun _ h => mem_pull.1 h.2) (fun _ h => mem_pull.1 h.1)
  choose u hu using fun p => (hc' p).1.exists_unit hZ z
  choose d hd using fun p => (hc' p).2.exists_unit hZ z
  refine ⟨⟨fun p => u p ^ r * d p ^ s⟩, fun p q => unit_ext_genPt hZ fun K _ x pt hx hg => ?_⟩
  obtain ⟨C, hC, eC⟩ := hu p K x pt hx.1 hg
  obtain ⟨C', hC', eC'⟩ := hu q K x pt hx.2 hg
  obtain ⟨M, hM, eM⟩ := hd p K x pt hx.1 hg
  obtain ⟨M', hM', eM'⟩ := hd q K x pt hx.2 hg
  obtain ⟨C₁, M₁, c₁, d₁, a₁, a₂, a₃, a₄, a₅⟩ := t₁ _ _ K x pt (mem_pull.1 hx.1.2) (mem_pull.1 hx.2.2)
  obtain ⟨C₂, M₂, c₂, d₂, b₁, b₂, b₃, b₄, b₅⟩ := t₂ _ _ K x pt (mem_pull.1 hx.1.1) (mem_pull.1 hx.2.1)
  have e₁ := det_square pt hC hC' a₁ b₁ ((hc' q).1.field hZ z x pt hx.2 hg).1 eC eC' a₃ b₃
  have e₂ := det_square pt hM hM' a₂ b₂ ((hc' q).2.field hZ z x pt hx.2 hg).1 eM eM' a₄ b₄
  refine (gm_res x pt _ hx _).trans (Eq.trans ?_ ((map_mul _ _ _).trans (congrArg₂ (· * ·)
    ((gm_div (A₁.pull f₁) (A₂.pull f₂) x pt p q hx).trans (congrArg₂ (fun a b => a * b⁻¹)
      ((gm_pull_g A₂ f₂ x pt _ _ hx.1.1 hx.2.1).trans b₅) ((gm_pull_g A₁ f₁ x pt _ _ hx.1.2 hx.2.2).trans a₅)))
    (gm_res x pt _ hx _))).symm)
  have v : ∀ p : (PUnit → A₂.ι) × (PUnit → A₁.ι), gm x pt ((A₂.pull f₂).U p.1 ⊓ (A₁.pull f₁).U p.2) (u p ^ r * d p ^ s) =
      gm x pt _ (u p) ^ r * gm x pt _ (d p) ^ s := fun p => by rw [map_mul, map_zpow, map_zpow]
  refine (v p).trans (Eq.trans ?_ (congrArg _ (v q)).symm)
  rw [e₁, e₂]
  simp only [mul_zpow, mul_inv, inv_zpow]
  ac_rfl
end GlobalTheory.FrameCmp
