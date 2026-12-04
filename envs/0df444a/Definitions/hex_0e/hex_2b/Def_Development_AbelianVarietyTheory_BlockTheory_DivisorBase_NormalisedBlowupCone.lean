-- Prove2me | Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_NormalisedBlowupCone
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_NormalisedBlowupCone
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T09:57:34.986146+00:00
-- url     : https://prove2.me/theorems/0e2b8c70-42ec-574c-80df-967191e1538c
-- title:
--   Normalised Blowup Cone
-- statement:
--   Definitions and structural lemmas for Normalised Blowup Cone, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/NormalisedBlowupCone.lean

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c0.hex_7a.Thm_Formalism_MainNotions_ModuliIntegralCharts_Loc_be_pos
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_8e.hex_7d.Thm_GlobalTheory_Toroidal_IsToricChart_forms
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal
namespace GlobalTheory.IndefiniteRowSideFullHecke.NormalisedBlowupCone
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
section Pol
def PosForm (H : Host E) (X : Type) [AddCommGroup X] [Module (𝓞 E) X] : Type :=
  {β : levelForms H 1 X // ∀ y, 0 ≤ (β : LinearMap.BilinForm ℤ X) y y}
variable {H : Host E}
abbrev PosForm.form {X : Type} [AddCommGroup X] [Module (𝓞 E) X] (β : PosForm H X) : LinearMap.BilinForm ℤ X := β.1.1
def PosForm.ofLevel {X : Type} [AddCommGroup X] [Module (𝓞 E) X] {N : ℕ} (γ : levelForms H N X)
    (h : ∀ y, 0 ≤ (γ : LinearMap.BilinForm ℤ X) y y) : PosForm H X :=
  ⟨⟨γ.1, γ.2.1, γ.2.2.1, fun _ _ => by simp⟩, h⟩
def IsCuspLattice (E : Type) [Field E] [NumberField E] (q : ℕ) (X : Type) [AddCommGroup X] [Module (𝓞 E) X] : Prop :=
  Module.Finite (𝓞 E) X ∧ Module.Projective (𝓞 E) X ∧ Module.finrank (𝓞 E) X ≤ q
def IsSemilinearOverK (H : Host E) {X X₁ : Type} [AddCommGroup X] [Module (𝓞 E) X] [AddCommGroup X₁] [Module (𝓞 E) X₁]
    (r : X →+ X₁) : Prop :=
  ∃ σ : 𝓞 E ≃+* 𝓞 E, σ H.rt = H.rt ∧ ∀ (a : 𝓞 E) (x : X), r (a • x) = σ a • r x
abbrev ConeFn (H : Host E) : Type 1 := ∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X], PosForm H X → ℕ
def IsPolarisation (q : ℕ) (ψ : ConeFn H) : Prop :=
  (∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X], IsCuspLattice E q X → ∀ β : PosForm H X,
    (β.1 ≠ 0 → 0 < ψ X β) ∧
    ∃ ℓ : levelForms H 1 X →ₗ[ℤ] ℤ, ℓ β.1 = ψ X β ∧ ∀ γ : PosForm H X, (ψ X γ : ℤ) ≤ ℓ γ.1) ∧
  ∀ (X X₁ : Type) [AddCommGroup X] [Module (𝓞 E) X] [AddCommGroup X₁] [Module (𝓞 E) X₁],
    IsCuspLattice E q X → IsCuspLattice E q X₁ → ∀ r : X →+ X₁, Function.Surjective r → IsSemilinearOverK H r →
      ∀ (β : PosForm H X) (β₁ : PosForm H X₁), (∀ y z, β.form y z = β₁.form (r y) (r z)) → ψ X β = ψ X₁ β₁
def IsConeOf (ψ : ConeFn H) {X : Type} [AddCommGroup X] [Module (𝓞 E) X] {m : ℕ} (γ : Fin m → PosForm H X) : Prop :=
  ∃ (N : ℕ) (ℓ : levelForms H 1 X →ₗ[ℤ] ℤ), 0 < N ∧ ∀ β : PosForm H X,
    (N * ψ X β : ℤ) ≤ ℓ β.1 ∧
      ((N * ψ X β : ℤ) = ℓ β.1 ↔ ∃ (k : ℕ) (n : Fin m → ℕ), 0 < k ∧ k • β.1 = ∑ i, n i • (γ i).1)
def NoEquivalentRays {X : Type} [AddCommGroup X] [Module (𝓞 E) X] {m : ℕ} (γ : Fin m → PosForm H X) : Prop :=
  ∀ (i j : Fin m) (g : X ≃+ X), IsSemilinearOverK H g.toAddMonoidHom →
    (∀ y z, (γ i).form y z = (γ j).form (g y) (g z)) → i = j
end Pol
section Blow
def IsNormalisedBlowup {U Z X : Scheme.{0}} (j : U ⟶ Z) (b : Z ⟶ X) (J : X.IdealSheafData) : Prop :=
  ∃ (B : Scheme.{0}) (π : B ⟶ X) (j' : U ⟶ B) (_ : QuasiCompact j') (_ : QuasiSeparated j')
    (e : Z ≅ j'.normalization),
    FinalTheorems.Blowup π J ∧ j ≫ e.hom = j'.toNormalization ∧ e.hom ≫ j'.fromNormalization ≫ π = b
def IsRelAmpleIdeal {Z X : Scheme.{0}} (ρ : Z ⟶ X) (I : Z.IdealSheafData) : Prop :=
  ∀ (U : X.affineOpens) (x : Z), x ∈ ρ ⁻¹ᵁ U.1 →
    ∃ (n : ℕ) (s : Γ(Z, ρ ⁻¹ᵁ U.1)) (V : Z.affineOpens), 0 < n ∧ x ∈ V.1 ∧ V.1 ≤ ρ ⁻¹ᵁ U.1 ∧
      ∀ (y : Z) (hy : y ∈ ρ ⁻¹ᵁ U.1), Z.presheaf.germ _ y hy s ∈ FinalTheorems.stalkId I y ^ n ∧
        (y ∈ V.1 ↔ FinalTheorems.stalkId I y ^ n = Ideal.span {Z.presheaf.germ _ y hy s})
def idealAlong {X : Scheme.{0}} (J : X.IdealSheafData) {R : Type} [CommRing R] (χ : Sp R ⟶ X) : Ideal R :=
  ((J.comap χ).ideal ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
example {X : Scheme.{0}} {R : Type} [CommRing R] (χ : Sp R ⟶ X) : idealAlong ⊤ χ = ⊤ := by
  simp [idealAlong, Ideal.map_top]
end Blow
section Main
variable {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O]
  {β : O →+* c.F}
def arcForm {O' : Type} [CommRing O'] [IsDomain O'] {b : O →+* O'} (a : ArcIn D l β O' b) : PosForm H a.D₀.X :=
  ⟨⟨a.be, a.be_symm, a.be_adj, fun _ _ => by simp⟩, fun y => by
    by_cases h : y = 0
    · simp [h]
    · exact (a.be_pos y h).le⟩
def chartRays {Z : Model Xo c β} {k : Type} [Field k] {m d : ℕ} {ξ : Sp (ChartRing k m d) ⟶ gen Z}
    {t : SAB H (Sp (ChartRing k m d))} {P : PELUnif (maximalIdeal (ChartRing k m d)) t}
    {γ : Fin m → levelForms H l.M' P.D.toPre.X} (h : IsToricChart Z ξ P γ) (i : Fin m) : PosForm H P.D.toPre.X :=
  PosForm.ofLevel (γ i) (h.forms.1 i)
def IsFanDivisor (Z : Model Xo c β) (ψ : ConeFn H) (I : (gen Z).IdealSheafData) : Prop :=
  FinalTheorems.EffCartier I ∧ (∀ x ∈ I.support, x ∈ genBd Z) ∧
  ∀ x ∈ genBd Z, ∃ (k : Type) (_ : Field k) (m d : ℕ) (ξ : Sp (ChartRing k m d) ⟶ gen Z)
    (t : SAB H (Sp (ChartRing k m d))) (P : PELUnif (maximalIdeal (ChartRing k m d)) t)
    (γ : Fin m → levelForms H l.M' P.D.toPre.X) (h : IsToricChart Z ξ P γ),
    ξ (closedPoint _) = x ∧ IsCuspLattice E D.q P.D.toPre.X ∧ IsConeOf ψ (chartRays h) ∧
    NoEquivalentRays (chartRays h) ∧ idealAlong I ξ = Ideal.span {∏ i, bdParam k m d i ^ ψ _ (chartRays h i)}
def AbelianAtVertical [IsLocalRing O] (Z : Model Xo c β) : Prop :=
  ∀ η : Z.X, Z.s η = closedPoint O → (∀ x : Z.X, Z.s x = closedPoint O → x ⤳ η → x = η) → η ∈ abLocus Z.t.G
variable {Y : Model Xo c β}
def idealQ (T : TorModel Y) (I : (gen T.Z).IdealSheafData) : (gen Y).IdealSheafData := I.map T.bQ
def idealInt (T : TorModel Y) (I : (gen T.Z).IdealSheafData) : Y.X.IdealSheafData := (idealQ T I).map (genι Y)
def ToricFacts (T : TorModel Y) (I : (gen T.Z).IdealSheafData) : Prop :=
  (idealQ T I).comap T.bQ = I ∧ IsRelAmpleIdeal T.bQ I ∧ IsNormalisedBlowup T.Z.jQ T.bQ (idealQ T I)
def IntegralBlowup (T : TorModel Y) (I : (gen T.Z).IdealSheafData) : Prop :=
  IsNormalisedBlowup T.Z.j T.b (idealInt T I) ∧ (idealInt T I).comap (genι Y) = idealQ T I ∧
    FinalTheorems.EffCartier ((idealInt T I).comap T.b) ∧ ((idealInt T I).comap T.b).comap (genι T.Z) = I
def ChartsMonomial (T : TorModel Y) (ψ : ConeFn H) (I : (gen T.Z).IdealSheafData) : Prop :=
  ∀ (O' : Type) [CommRing O'] [IsDomain O'] [CharZero O'] (b' : O →+* O') (ϖ : O') (a : ArcIn D l β O' b')
    (χ : Sp (PowerSeries O') ⟶ Y.X), IsArcBase O' ϖ → IsArcChart Y a ϖ χ →
      IsCuspLattice E D.q a.D₀.X ∧
      idealAlong (idealInt T I) χ = Ideal.span {PowerSeries.X ^ ψ _ (arcForm a)} ∧
      ∃ χ'' : Sp (PowerSeries O') ⟶ T.Z.X, χ'' ≫ T.b = χ ∧ IsArcChart T.Z a ϖ χ'' ∧
        ∀ χ₁ : Sp (PowerSeries O') ⟶ T.Z.X, χ₁ ≫ T.b = χ → χ₁ = χ''
def HasToroidalBlowup [IsLocalRing O] (Y : Model Xo c β) : Prop :=
  ∃ (ψ : ConeFn H) (T : TorModel Y) (I : (gen T.Z).IdealSheafData),
    IsPolarisation D.q ψ ∧ IsFanDivisor T.Z ψ I ∧ ToricFacts T I ∧ IntegralBlowup T I ∧ ChartsMonomial T ψ I ∧
    T.Z.LevelActs ∧ T.Z.N4 ∧ AbelianAtVertical T.Z
end Main
def ToroidalModelExists : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H),
    IsAbelianGalois ℚ E → Odd (D.p + D.q) → D.q < D.p →
    ∀ (p : ℕ) (W : ValuationSubring ℂ), p.Prime → (p : ℂ) ∈ W.nonunits →
    ∀ (l : Level H) (Xo : Moduli D l) (c : Coeff l), l.GoodAt p →
    ∀ Y : Model Xo c (c.V W).subtype, Y.LevelStructureConditions p → Y.SplitFibres → Y.N3 → Y.N4 → HasToroidalBlowup Y
end GlobalTheory.IndefiniteRowSideFullHecke.NormalisedBlowupCone


