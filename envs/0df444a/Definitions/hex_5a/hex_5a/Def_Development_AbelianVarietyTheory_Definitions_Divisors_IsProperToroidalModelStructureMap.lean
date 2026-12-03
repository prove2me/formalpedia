-- Prove2me | Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T07:52:50.536755+00:00
-- url     : https://prove2.me/theorems/5a5a96a0-c430-5959-9b71-639a7ada178a
-- title:
--   Is Proper Toroidal Model Structure Map
-- statement:
--   Definitions and structural lemmas for Is Proper Toroidal Model Structure Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsProperToroidalModelStructureMap.lean

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_b6.hex_fb.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WChartsC
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_8b.hex_56.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcVarZpowInjective
import Definitions.hex_18.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_TrFormBaseChangeNondegenerate
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfIsDiscreteValuationRing
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ca.hex_8f.Thm_GlobalTheory_ExtendRig_isRegularRing_stalk
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_30.hex_a8.Thm_GlobalTheory_isRegularRing_of_smooth
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_eb.hex_25.Thm_ReciprocityTheory_AnForm_R_sncAt_of_not_mem
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
namespace GlobalTheory.Toroidal
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
section Forms
variable (H : Host E) (N : ℕ) (X : Type) [AddCommGroup X] [Module (𝓞 E) X]
def levelForms : Submodule ℤ (LinearMap.BilinForm ℤ X) where
  carrier := {β | (∀ y z, β y z = β z y) ∧ (∀ (a : 𝓞 E) y z, β (a • y) z = β y (H.bar a • z)) ∧ ∀ y z, (N : ℤ) ∣ β y z}
  add_mem' := by
    rintro β γ ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨fun y z => ?_, fun a y z => ?_, fun y z => ?_⟩
    · simp only [LinearMap.add_apply, h1 y z, k1 y z]
    · simp only [LinearMap.add_apply, h2 a y z, k2 a y z]
    · exact dvd_add (h3 y z) (k3 y z)
  zero_mem' := by simp
  smul_mem' := by
    rintro n β ⟨h1, h2, h3⟩
    refine ⟨fun y z => ?_, fun a y z => ?_, fun y z => ?_⟩
    · simp only [LinearMap.smul_apply, h1 y z]
    · simp only [LinearMap.smul_apply, h2 a y z]
    · exact Dvd.dvd.mul_left (h3 y z) n
variable {H N X}
variable (H N X) in

def toSymB : levelForms H N X →ₗ[ℤ] Formalism.MainNotions.ModuliIntegralCharts.SymB (fun x : E => IsCMField.complexConj E x) X where
  toFun β := ⟨(β : LinearMap.BilinForm ℤ X).compr₂ (Algebra.linearMap ℤ ℝ), fun a b => by
      simp only [LinearMap.compr₂_apply, β.2.1 a b], fun c c' h a b => by
      have : c' = H.bar c := RingOfIntegers.ext (h.trans (H.bar_eq c).symm)
      simp only [LinearMap.compr₂_apply, this, β.2.2.1 c a b]⟩
  map_add' β γ := by ext a b; simp
  map_smul' n β := by ext a b; simp
@[simp] theorem toSymB_apply (β : levelForms H N X) (a b : X) :
    (toSymB H N X β : X →ₗ[ℤ] X →ₗ[ℤ] ℝ) a b = ((β : LinearMap.BilinForm ℤ X) a b : ℝ) := by
  simp [toSymB]
end Forms
section Part
variable {L : Type} [AddCommGroup L] {m : ℕ}
def IsPartOfBasis (v : Fin m → L) : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin m ⊕ Fin n) ℤ L), ∀ i, b (Sum.inl i) = v i
theorem IsPartOfBasis.isUnit_of_smul {v : Fin m → L} (h : IsPartOfBasis v) {i : Fin m} {k : ℤ} {w : L}
    (hw : k • w = v i) : IsUnit k := by
  obtain ⟨n, b, hb⟩ := h
  have := congrArg (fun x => b.repr x (Sum.inl i)) (hw.trans (hb i).symm)
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_eq_same] at this
  exact IsUnit.of_mul_eq_one _ this
example (w : L) : ¬ IsPartOfBasis ![(2 : ℤ) • w] := fun h => by
  have := h.isUnit_of_smul (i := 0) (k := 2) (w := w) rfl
  rcases Int.isUnit_iff.1 this with h | h <;> omega
example : IsPartOfBasis ![(Pi.single (Sum.inl 0) 1 : Fin 1 ⊕ Fin 1 → ℤ)] :=
  ⟨1, Pi.basisFun ℤ _, fun i => by fin_cases i; simp⟩
end Part
section Monomial
variable {R : Type} [CommRing R] [IsDomain R] {m : ℕ}
def IsMonomial (Dg : DegPre R) (t : Fin m → R) (β : Fin m → LinearMap.BilinForm ℤ Dg.X) : Prop :=
  ∀ y, ∃ (u : Rˣ) (n : Fin m → ℕ), (∀ i, β i y y = 2 * n i) ∧ PsiCoord Dg y (u * ∏ i, t i ^ n i)
variable {Dg : DegPre R} {t : Fin m → R} {β : Fin m → LinearMap.BilinForm ℤ Dg.X}
end Monomial
section Charts
def IsEtaleCompletion {A R : Type} [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R] (φ : A →+* R) : Prop :=
  φ.Flat ∧ (maximalIdeal A).map φ = maximalIdeal R ∧ ((residue R).comp φ).Finite
variable {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O]
  {β : O →+* c.F}
abbrev gen (Y : Model Xo c β) : Scheme.{0} := pullback Y.s (spMap β)
abbrev genι (Y : Model Xo c β) : gen Y ⟶ Y.X := pullback.fst Y.s (spMap β)
abbrev genStr (Y : Model Xo c β) : gen Y ⟶ Sp c.F := pullback.snd Y.s (spMap β)
def genBd (Y : Model Xo c β) : Closeds (gen Y) :=
  ⟨(Set.range Y.jQ)ᶜ, (haveI := Y.jQ_open; Y.jQ.isOpenEmbedding.isOpen_range).isClosed_compl⟩
abbrev genBdIdeal (Y : Model Xo c β) : (gen Y).IdealSheafData := Scheme.IdealSheafData.vanishingIdeal (genBd Y)
abbrev ChartRing (k : Type) [Field k] (m d : ℕ) : Type := MvPowerSeries (Fin m ⊕ Fin d) k
instance isDomain_chartRing (k : Type) [Field k] (m d : ℕ) : IsDomain (ChartRing k m d) := NoZeroDivisors.to_isDomain _
abbrev bdParam (k : Type) [Field k] (m d : ℕ) (i : Fin m) : ChartRing k m d := MvPowerSeries.X (Sum.inl i)
def IsToricChart (Z : Model Xo c β) {k : Type} [Field k] {m d : ℕ} (ξ : Sp (ChartRing k m d) ⟶ gen Z)
    {t : SAB H (Sp (ChartRing k m d))} (P : PELUnif (maximalIdeal (ChartRing k m d)) t)
    (γ : Fin m → levelForms H l.M' P.D.toPre.X) : Prop :=
  IsEtaleCompletion (Scheme.stalkClosedPointTo ξ).hom ∧
  (FinalTheorems.stalkId (genBdIdeal Z) (ξ (closedPoint _))).map (Scheme.stalkClosedPointTo ξ).hom =
    Ideal.span {∏ i, bdParam k m d i} ∧
  (∀ p : Sp (ChartRing k m d), ξ p ∈ genBd Z ↔ ∏ i, bdParam k m d i ∈ p.asIdeal) ∧
  Nonempty (SABMap t Z.t (ξ ≫ genι Z)) ∧ P.TorsionIso ∧
  IsMonomial P.D.toPre (bdParam k m d) (fun i => γ i) ∧ IsPartOfBasis γ
def HasToricChart (Z : Model Xo c β) (x : gen Z) : Prop :=
  ∃ (k : Type) (_ : Field k) (m d : ℕ) (ξ : Sp (ChartRing k m d) ⟶ gen Z) (t : SAB H (Sp (ChartRing k m d)))
    (P : PELUnif (maximalIdeal (ChartRing k m d)) t) (γ : Fin m → levelForms H l.M' P.D.toPre.X),
    ξ (closedPoint _) = x ∧ IsToricChart Z ξ P γ
namespace IsToricChart
variable {Z : Model Xo c β} {k : Type} [Field k] {m d : ℕ} {ξ : Sp (ChartRing k m d) ⟶ gen Z}
  {t : SAB H (Sp (ChartRing k m d))} {P : PELUnif (maximalIdeal (ChartRing k m d)) t}
  {γ : Fin m → levelForms H l.M' P.D.toPre.X}
end IsToricChart
def IsArcBase (O' : Type) [CommRing O'] [IsDomain O'] (ϖ : O') : Prop :=
  (IsField O' ∧ ϖ = 1) ∨ (IsDiscreteValuationRing O' ∧ Irreducible ϖ ∧ IsAdicComplete (Ideal.span {ϖ}) O')
def IsArcChart (Y : Model Xo c β) {O' : Type} [CommRing O'] [IsDomain O'] {b : O →+* O'} (a : ArcIn D l β O' b) (ϖ : O')
    (χ : Sp (PowerSeries O') ⟶ Y.X) : Prop :=
  χ ≫ Y.s = spMap (PowerSeries.C (R := O')) ≫ spMap b ∧
  (∀ x : Sp (PowerSeries O'), χ x ∈ abLocus Y.t.G ↔ PowerSeries.X ∉ x.asIdeal) ∧
  (∀ x : Sp (PowerSeries O'), PowerSeries.C ϖ * PowerSeries.X ∉ x.asIdeal → χ x ∈ Set.range Y.j) ∧
  Y.HasArcData a (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := O')) PowerSeries.X χ
end Charts
section Model
variable {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O]
  {β : O →+* c.F}
structure TorModel (Y : Model Xo c β) where

  Z : Model Xo c β

  b : Z.X ⟶ Y.X

  b_s : b ≫ Y.s = Z.s

  j_b : Z.j ≫ b = Y.j

  pull : SABMap Z.t Y.t b

  pull_univ : ∀ (T : Scheme.{0}) (g₁ : T ⟶ Z.oF.t.G.left) (g₂ : T ⟶ Y.oF.t.G.left),
    g₁ ≫ Z.m0.toSABMap.φ = g₂ ≫ Y.m0.toSABMap.φ → g₁ ≫ Z.oF.t.G.hom = g₂ ≫ Y.oF.t.G.hom →
      g₁ ≫ Z.m.φ ≫ pull.φ = g₂ ≫ Y.m.φ

  smooth : SmoothOfRelativeDimension D.dim (genStr Z)

  snc : FinalTheorems.Snc (genBdIdeal Z)

  toric : ∀ x ∈ genBd Z, HasToricChart Z x

  lifts : ∀ (O' : Type) [CommRing O'] [IsDomain O'] [CharZero O'] (b' : O →+* O') (ϖ : O') (a : ArcIn D l β O' b')
    (χ : Sp (PowerSeries O') ⟶ Y.X), IsArcBase O' ϖ → IsArcChart Y a ϖ χ → ∃ χ'' : Sp (PowerSeries O') ⟶ Z.X, χ'' ≫ b = χ

  BD : EffCartierData Z.X

  BD_supp : ∀ x ∈ BD.idealSheaf.support, x ∉ abLocus Z.t.G

  BD_pos : ∀ x ∈ genBd Z, genι Z x ∈ BD.idealSheaf.support

  m0 : ℕ

  torModel_multiplicity_pos : 0 < m0
theorem isProper_toroidalModel_structureMap (Y : Model Xo c β) : IsProper Y.s := by
  obtain ⟨N, i, hi, e⟩ := Y.proj
  have := isProper_str O N
  rw [← e]
  infer_instance
theorem isProper_genStr (Y : Model Xo c β) : IsProper (genStr Y) :=
  haveI := isProper_toroidalModel_structureMap Y
  inferInstance
namespace TorModel
variable {Y : Model Xo c β} (T : TorModel Y)
instance isProper_b : IsProper T.b := by
  have := isProper_toroidalModel_structureMap Y
  have : IsProper (T.b ≫ Y.s) := T.b_s ▸ isProper_toroidalModel_structureMap T.Z
  exact IsProper.of_comp T.b Y.s
def bQ : gen T.Z ⟶ gen Y :=
  pullback.map _ _ _ _ T.b (𝟙 _) (𝟙 _) (by rw [Category.comp_id, T.b_s]) (by rw [Category.comp_id, Category.id_comp])
@[reassoc (attr := simp)] theorem bQ_genι : T.bQ ≫ genι Y = genι T.Z ≫ T.b := pullback.lift_fst _ _ _
@[reassoc (attr := simp)] theorem bQ_genStr : T.bQ ≫ genStr Y = genStr T.Z :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)
instance isProper_bQ : IsProper T.bQ := by
  have := isProper_genStr Y
  have : IsProper (T.bQ ≫ genStr Y) := T.bQ_genStr ▸ isProper_genStr T.Z
  exact IsProper.of_comp T.bQ (genStr Y)
@[reassoc (attr := simp)] theorem jQ_bQ : T.Z.jQ ≫ T.bQ = Y.jQ := by
  apply pullback.hom_ext
  · rw [Category.assoc, bQ_genι, ← Category.assoc]
    exact T.j_b
  · rw [Category.assoc, bQ_genStr, T.Z.jQ_over, Y.jQ_over]
def withDivisor (BD : EffCartierData T.Z.X) (h₁ : ∀ x ∈ BD.idealSheaf.support, x ∉ abLocus T.Z.t.G)
    (h₂ : ∀ x ∈ genBd T.Z, genι T.Z x ∈ BD.idealSheaf.support) (m0 : ℕ) (h : 0 < m0) : TorModel Y :=
  { T with BD := BD, BD_supp := h₁, BD_pos := h₂, m0 := m0, torModel_multiplicity_pos := h }
end TorModel
theorem smooth_of_surjective (Y : Model Xo c β) (h : Function.Surjective Y.jQ) :
    SmoothOfRelativeDimension D.dim (genStr Y) := by
  have := Y.jQ_open
  have : Surjective Y.jQ := ⟨h⟩
  have : IsIso Y.jQ := isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by
    ext x; simpa using h x)
  have := Xo.smooth
  have e : genStr Y = inv Y.jQ ≫ pullback.snd _ _ := by rw [IsIso.eq_inv_comp, Y.jQ_over]
  have hs : SmoothOfRelativeDimension D.dim
      (pullback.snd Xo.s (spMap (IntermediateField.inclusion c.le).toRingHom)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback (IsPullback.of_hasPullback _ _) Xo.smooth
  rw [e]
  have := smoothOfRelativeDimension_comp 0 D.dim (inv Y.jQ)
    (pullback.snd Xo.s (spMap (IntermediateField.inclusion c.le).toRingHom))
  rwa [Nat.zero_add] at this
def TorModel.ofNoBoundary (Y : Model Xo c β) (h : Function.Surjective Y.jQ) : TorModel Y where
  Z := Y
  b := 𝟙 _
  b_s := Category.id_comp _
  j_b := Category.comp_id _
  pull := ObjComp.sabMapId Y.t
  pull_univ T g₁ g₂ h₁ h₂ := by
    obtain rfl : g₁ = g₂ := Y.m0.cart.1.hom_ext h₁ h₂
    exact congrArg (g₁ ≫ ·) (Category.comp_id _)
  smooth := smooth_of_surjective Y h
  snc x := by
    have := smooth_of_surjective Y h
    have : Smooth (genStr Y) := SmoothOfRelativeDimension.smooth D.dim _
    have hr := ExtendRig.isRegularRing_stalk isRegularRing_of_smooth c.F (genStr Y) x
    exact sncAt_of_not_mem _ x (fun hx => hx (h x)) (IsRegularLocalRing.of_isRegularRing_of_isLocalRing _)
  toric x hx := (hx (h x)).elim
  lifts _ _ _ _ _ _ _ χ _ _ := ⟨χ, Category.comp_id _⟩
  BD := EffCartierData.zero _
  BD_supp x hx := by
    refine (((EffCartierData.zero Y.X).mem_support_iff PUnit.unit (x := x) trivial).1 hx ?_).elim
    change x ∈ Y.X.basicOpen (1 : Γ(Y.X, ⊤))
    simp
  BD_pos x hx := (hx (h x)).elim
  m0 := 1
  torModel_multiplicity_pos := one_pos
end Model
end GlobalTheory.Toroidal


