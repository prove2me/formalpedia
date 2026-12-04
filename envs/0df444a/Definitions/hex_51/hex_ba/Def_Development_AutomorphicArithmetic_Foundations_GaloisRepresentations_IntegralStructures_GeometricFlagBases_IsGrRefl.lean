-- Prove2me | Definitions.hex_51.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_IsGrRefl
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_IsGrRefl
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T17:06:10.537032+00:00
-- url     : https://prove2.me/theorems/51ba63e7-aa9e-5d86-a450-a51230637ad7
-- title:
--   Is Gr Refl
-- statement:
--   Definitions and structural lemmas for Is Gr Refl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/GeometricFlagBases/IsGrRefl.lean

import Mathlib
import Definitions.hex_9e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IdTower
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_8a.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericMulOfProd
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_b8.hex_34.Thm_GlobalTheory_CechDR_cechDeRhamTotalCocyclesTwo_one
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain GlobalTheory.EtC TensorProduct
open GlobalTheory.GalV (HTower Htot hop galV Splits IsCorrOp IsGalois)
open GlobalTheory.HodgeCoh (hodgeH hodgeTrace hodgePull)
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace UpperTheory.Gal.Int.Geo
def FEt {Y X : Scheme.{0}} (f : Y ⟶ X) (d : ℕ) : Prop :=
  IsFinite f ∧ Etale f ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Spec (CommRingCat.of K) ⟶ X),
    Nat.card {y : Spec (CommRingCat.of K) ⟶ Y // y ≫ f = x} = d
section Tower
variable {k : Type} [Field k]
def Nice (H : HTower k) : Prop := Smooth H.q ∧ IsProjOver H.q ∧ ∀ g, ∃ d, FEt (H.s g) d
def bc (H : HTower k) (K : Type) [Field K] [Algebra k K] : HTower K where
  Γ := H.Γ
  Z := H.geomZ K
  q := pullback.snd _ _
  Y g := GlobalTheory.Et.geom K (H.s g ≫ H.q)
  s g := H.sΩ K g
  t g := H.tΩ K g
  comm g := by
    simp only [HTower.sΩ, HTower.tΩ, GlobalTheory.Et.geomMap]
    erw [pullback.lift_snd, pullback.lift_snd]
def bcAlong (H : HTower k) {K : Type} [Field K] (τ : k →+* K) : HTower K := letI := τ.toAlgebra; bc H K
def IsHEig (H : HTower k) (θ : H.Γ → k) (a b : ℕ) (x : hodgeH H.q a b) : Prop :=
  ∀ g, ∃ (_ : IsFinite (H.s g)) (_ : Etale (H.s g)),
    hodgeTrace (s := H.q) (s' := H.s g ≫ H.q) (f := H.s g) rfl a b (hodgePull (s := H.q) (s' := H.s g ≫ H.q) (H.comm g) a b x) = θ g • x
def HOcc (H : HTower k) (θ : H.Γ → k) (a : ℕ) : Prop := ∃ (b : ℕ) (x : hodgeH H.q a b), x ≠ 0 ∧ IsHEig H θ a b x
variable (l : ℕ) [Fact l.Prime] (H : HTower k) (Ω : Type) [Field Ω] [Algebra k Ω] (L : Type) [Field L] [Algebra ℚ_[l] L]
def piece (θ : H.Γ → L) : Submodule L (L ⊗[ℚ_[l]] Htot l (sch.obj (H.geomZ Ω))) :=
  ⨅ g, Module.End.eigenspace ((hop l H Ω g).baseChange L) (θ g)
def IsMat (θ : H.Γ → L) {d : ℕ} (ρ : (Ω ≃ₐ[k] Ω) →* GL (Fin d) L) : Prop :=
  ∃ b : Module.Basis (Fin d) L (piece l H Ω L θ), ∀ σ j,
    galV l H Ω L σ (b j).1 = ∑ i, (ρ σ : Matrix (Fin d) (Fin d) L) i j • (b i).1
end Tower
def IsGr {Γ L : Type} [Group Γ] [Field L] {d : ℕ} (ρ₀ ρ : Γ →* GL (Fin d) L) : Prop :=
  ∃ c : Fin d → ℕ, ∀ g, (ρ₀ g : Matrix (Fin d) (Fin d) L).BlockTriangular c ∧
    ∀ i j, (ρ g : Matrix (Fin d) (Fin d) L) i j = if c i = c j then (ρ₀ g : Matrix (Fin d) (Fin d) L) i j else 0
section Cover
variable {k : Type} [Field k] {L : Type} [Field L]
abbrev gen (O k : Type) [CommRing O] [Field k] [Algebra O k] : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of O) :=
  Spec.map (CommRingCat.ofHom (algebraMap O k))
structure Cover (H : HTower k) (θ : H.Γ → L) (O : Type) [CommRing O] [Algebra O k] : Type 1 where
  Y : Scheme.{0}
  p : Y ⟶ Spec (CommRingCat.of O)
  smooth : Smooth p
  proj : IsProjOver p
  π : H.Z ⟶ Y
  ov : π ≫ p = H.q ≫ gen O k
  Δ : Type
  [grp : Group Δ]
  [fin : Finite Δ]
  a : Δ → (H.Z ⟶ H.Z)
  finπ : IsFinite (pullback.lift π H.q ov)
  etπ : Etale (pullback.lift π H.q ov)
  one : a 1 = 𝟙 _
  mul : ∀ g h, a (g * h) = a g ≫ a h
  spl : Splits (pullback.lift π H.q ov) (pullback.lift π H.q ov) a
  fix : ∀ δ, ∃ g, IsIso (H.s g) ∧ H.t g = H.s g ≫ a δ ∧ θ g = 1
  dim : ∃ d, SmoothOfRelativeDimension d p
attribute [instance] Cover.grp Cover.fin
variable {H : HTower k} {θ : H.Γ → L} {O : Type} [CommRing O] [Algebra O k]
def Cover.Onto (C : Cover H θ O) : Prop := Surjective (pullback.lift C.π H.q C.ov)
def Cover.Lies (C : Cover H θ O) (g : H.Γ) {T : Scheme.{0}} (s t : T ⟶ C.Y) (m : ℕ) : Prop :=
  0 < m ∧ ∃ (κ : H.Y g ⟶ T) (h : H.s g ≫ C.π = κ ≫ s), κ ≫ t = H.t g ≫ C.π ∧ FEt (pullback.lift (H.s g) κ h) m
def Cover.Good (C : Cover H θ O) : Prop :=
  ∀ g, ∃ (T : Scheme.{0}) (s t : T ⟶ C.Y) (d m : ℕ), FEt s d ∧ t ≫ C.p = s ≫ C.p ∧ C.Lies g s t m
def Cover.Cong (C : Cover H θ O) (p f n : ℕ) (ϑ : ℕ → L) : Prop :=
  ∃ (ϖ : O) (T : Fin (n + 1) → crystallineComparison.Corr p C.Y) (γ : Fin (n + 1) → H.Γ) (m : Fin (n + 1) → ℕ), Irreducible ϖ ∧
    crystallineComparison.PtId p (p ^ f) n (crystallineComparison.fn C.p ϖ) T ∧
    ∀ j, (T j).r ≫ C.p = (T j).p ≫ C.p ∧ C.Lies (γ j) (T j).p (T j).r (m j) ∧ θ (γ j) = m j * ϑ j
end Cover
section Place
variable {E : Type} [Field E] [NumberField E] {L : Type} [Field L]
abbrev Ow (w : HeightOneSpectrum (𝓞 E)) : Type := ↥(w.valuation E).valuationSubring
variable (H : HTower E) (θ : H.Γ → L) (w : HeightOneSpectrum (𝓞 E))
def GoodAt : Prop := ∃ C : Cover H θ (Ow w), C.Onto ∧ C.Good
def GoodAtW : Prop := ∃ C : Cover H θ (Ow w), C.Good
def CongAt (n : ℕ) (ϑ : ℕ → L) : Prop :=
  ∃ (C : Cover H θ (Ow w)) (p f : ℕ), p.Prime ∧ (p : 𝓞 E) ∈ w.asIdeal ∧ Ideal.absNorm w.asIdeal = p ^ f ∧ C.Onto ∧ C.Cong p f n ϑ
def CongAtW (n : ℕ) (ϑ : ℕ → L) : Prop :=
  ∃ (C : Cover H θ (Ow w)) (p f : ℕ), p.Prime ∧ (p : 𝓞 E) ∈ w.asIdeal ∧ Ideal.absNorm w.asIdeal = p ^ f ∧ C.Cong p f n ϑ
end Place
end UpperTheory.Gal.Int.Geo
end


