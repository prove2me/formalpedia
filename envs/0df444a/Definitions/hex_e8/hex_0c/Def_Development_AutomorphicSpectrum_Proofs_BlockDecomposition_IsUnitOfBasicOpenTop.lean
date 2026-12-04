-- Prove2me | Definitions.hex_e8.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitOfBasicOpenTop
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitOfBasicOpenTop
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:10:23.050148+00:00
-- url     : https://prove2.me/theorems/e80cb11c-355e-58fb-b781-efb676f28883
-- title:
--   Is Unit Of Basic Open Top
-- statement:
--   Definitions and structural lemmas for Is Unit Of Basic Open Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsUnitOfBasicOpenTop.lean

import Mathlib
import Definitions.hex_74.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BaseCompat
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_c1.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToH0BijectiveOfInitial
import Definitions.hex_c3.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHBijOfRes
import Definitions.hex_61.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatBaseChangeCohomology
import Definitions.hex_51.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijective
import Definitions.hex_79.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatOfEtalePoly
import Definitions.hex_57.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGood
import Definitions.hex_03.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSmoothCoordinateCover
import Definitions.hex_9f.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpen
import Definitions.hex_9b.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedCohomologyOfFrame
import Definitions.hex_9d.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeUniversal
import Definitions.hex_db.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeExpansion
import Definitions.hex_30.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedEnvelopeFiltrationQuotient
import Definitions.hex_c8.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedEnvelopeTorsionFree
import Definitions.hex_e3.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StdSomeZero
import Theorems.hex_11.hex_9f.Thm_CrystallineSemistableComparison_Auxfb_hom_ext
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_18.hex_01.Thm_GlobalTheory_CompanionTheory_CosieveBC_hom_ext
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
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
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul


set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.B CrystallineSemistableComparison.Pb DividedPowers CompanionTheory.KM.G4 GlobalTheory.CompanionTheory.KMGys ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.KMGys.Trace
namespace GlobalTheory.CompanionTheory.KMVan
section Sc
variable {R : Type} [CommRing R] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
structure Sc (Φ : PDF R C) (Λ : Type) [CommRing Λ] where
  ρ : ∀ T : C, Λ →+* Φ.A.obj T
  nat : ∀ {T T' : C} (φ : T ⟶ T') (a : Λ), (Φ.A.map φ).hom (ρ T a) = ρ T' a
variable {Φ : PDF R C} {Λ : Type} [CommRing Λ]
def Sc.A (S : Sc Φ Λ) : C ⥤ CommAlgCat.{0} Λ where
  obj T := letI := (S.ρ T).toAlgebra; CommAlgCat.of Λ (Φ.A.obj T)
  map {T T'} f :=
    letI := (S.ρ T).toAlgebra; letI := (S.ρ T').toAlgebra
    CommAlgCat.ofHom { (Φ.A.map f).hom.toRingHom with commutes' := S.nat f }
  map_id T := by
    letI := (S.ρ T).toAlgebra
    ext x
    exact congrArg (fun g => g.hom x) (Φ.A.map_id T)
  map_comp {T T' T''} f g := by
    letI := (S.ρ T).toAlgebra; letI := (S.ρ T'').toAlgebra
    ext x
    exact congrArg (fun g => g.hom x) (Φ.A.map_comp f g)
def Sc.site (S : Sc Φ Λ) : PDF Λ C where
  A := S.A
  J := ⟨fun T => Φ.J.S T, fun φ _ hx => Φ.J.map_mem φ hx⟩
  dp {T} k x := Φ.dp (T := T) k x
  dp_zero := Φ.dp_zero
  dp_one := Φ.dp_one
  dp_zero_right := Φ.dp_zero_right
  dp_add := Φ.dp_add
  dp_map φ := Φ.dp_map φ
def Sc.poly (S : Sc Φ Λ) (Q : Poly Φ) : Poly S.site where
  P := Q.P
  j := Q.j
  X := Q.X
  X_mem := Q.X_mem
  univ := Q.univ
  span := Q.span
def Sc.frame (S : Sc Φ Λ) {d : ℕ} (E : Frame Φ d) : Frame S.site d where
  D := E.D
  ne := E.ne
  τ := E.τ
  mem := E.mem
  add := E.add
  nat := E.nat
  bij := E.bij
def Sc.res (S : Sc Φ Λ) (G : C' ⥤ C) : Sc (Φ.res G) Λ where
  ρ T := S.ρ (G.obj T)
  nat φ a := S.nat (G.map φ) a
def Sc.loc (S : Sc Φ Λ) (Y : Λ) (G : C' ⥤ C) (hu : ∀ T, IsUnit (S.ρ (G.obj T) Y)) :
    Sc (Φ.res G) (Localization.Away Y) where
  ρ T := IsLocalization.Away.lift Y (hu T)
  nat {T T'} φ a := by
    have e : ((Φ.A.map (G.map φ)).hom.toRingHom).comp (IsLocalization.Away.lift Y (hu T)) =
        IsLocalization.Away.lift (S := Localization.Away Y) Y (hu T') := by
      refine IsLocalization.ringHom_ext (Submonoid.powers Y) (RingHom.ext fun a => ?_)
      simp only [RingHom.comp_apply, IsLocalization.Away.lift_eq]
      exact S.nat (G.map φ) a
    exact RingHom.congr_fun e a
def Sc.mor (S : Sc Φ Λ) (Y : Λ) (G : C' ⥤ C) (hu : ∀ T, IsUnit (S.ρ (G.obj T) Y)) :
    SMor S.site (S.loc Y G hu).site (algebraMap Λ (Localization.Away Y)) where
  G := G
  ρ T := RingHom.id _
  comm T a := (IsLocalization.Away.lift_eq Y (hu T) a).symm
  nat _ _ := rfl
  mem _ _ hx := hx
  dp _ _ _ _ := rfl
end Sc
end GlobalTheory.CompanionTheory.KMVan
namespace GlobalTheory.CompanionTheory.KMVan
section Loc
open TensorProduct
variable {R : Type} [CommRing R] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
  {Φ : PDF R C} {Λ : Type} [CommRing Λ]
abbrev Fs (S : Sc Φ Λ) : C ⥤ ModuleCat.{0} Λ := sq (IdF.top S.site.A) (IdF.bot S.site.A)
theorem le_top' (S : Sc Φ Λ) (Y : Λ) (G : C' ⥤ C) (hu : ∀ T, IsUnit (S.ρ (G.obj T) Y)) (c : Localization.Away Y) :
    (S.mor Y G hu).LeC c (IdF.top S.site.A) (IdF.top (S.loc Y G hu).site.A) := fun _ _ _ => trivial
theorem le_bot' (S : Sc Φ Λ) (Y : Λ) (G : C' ⥤ C) (hu : ∀ T, IsUnit (S.ρ (G.obj T) Y)) (c : Localization.Away Y) :
    (S.mor Y G hu).LeC c (IdF.bot S.site.A) (IdF.bot (S.loc Y G hu).site.A) := fun T x hx => by
  have h : x = 0 := hx
  subst h
  rw [map_zero, mul_zero]
  exact Ideal.zero_mem _
def mc (S : Sc Φ Λ) (Y : Λ) (G : C' ⥤ C) (hu : ∀ T, IsUnit (S.ρ (G.obj T) Y)) (c : Localization.Away Y) :
    CH.Mor (Fs S) (Fs (S.loc Y G hu)) (algebraMap Λ (Localization.Away Y)) :=
  (S.mor Y G hu).sqC c (le_top' S Y G hu c) (le_bot' S Y G hu c)
end Loc
end GlobalTheory.CompanionTheory.KMVan
namespace GlobalTheory.CompanionTheory.KMVan
open TensorProduct
end GlobalTheory.CompanionTheory.KMVan
namespace GlobalTheory.CompanionTheory.KMVan
open TensorProduct
section D
variable {R : Type} [CommRing R] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
  {Φ : PDF R C} {Λ : Type} [CommRing Λ]
end D
end GlobalTheory.CompanionTheory.KMVan
namespace GlobalTheory.CompanionTheory.KMVan
open TensorProduct
section LT
variable {R : Type} [CommRing R] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
  {Φ : PDF R C} {Λ : Type} [CommRing Λ]
end LT
end GlobalTheory.CompanionTheory.KMVan
namespace GlobalTheory.CompanionTheory.KMVan
section FV
variable {R : Type} [CommRing R]
end FV
end GlobalTheory.CompanionTheory.KMVan
namespace GlobalTheory.CompanionTheory.KMVan
section PS
open CrystallineSemistableComparison.Pb.Site GlobalTheory.PDA GlobalTheory.CompanionTheory.ChartLocBc
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ}
  {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
end PS
section Res
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
def polyRes (Q : Poly Φ) (W : ObjectProperty C) (hW : Cosieve W) : Poly (Φ.res W.ι) where
  P T := ⟨Q.P T.obj, hW (Q.j T.obj) T.property⟩
  j T := ObjectProperty.homMk (Q.j T.obj)
  X T := Q.X T.obj
  X_mem T := Q.X_mem T.obj
  univ {T T'} φ x hx := by
    obtain ⟨ψ, ⟨h1, h2⟩, hu⟩ := Q.univ φ.hom x hx
    refine ⟨ObjectProperty.homMk ψ, ⟨ObjectProperty.hom_ext _ h1, h2⟩, ?_⟩
    rintro ψ' ⟨h3, h4⟩
    exact ObjectProperty.hom_ext _ (hu ψ'.hom ⟨congrArg (fun f => f.hom) h3, h4⟩)
  span T z := Q.span T.obj z
end Res
section Fr
open CrystallineSemistableComparison.Pb.Site
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ}
  {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I} {V : X.Opens} {d : ℕ}
def chFrame (c : Chart γ p q κ V d) (h : c.Good) {C₀ : Type 1} [Category.{0} C₀] (G : C₀ ⥤ Thick (nlFun γ p X q κ))
    [G.Full] [G.Faithful] (hV : ∀ T, InU V (G.obj T)) (D₀ : C₀) (ε : c.D ⟶ G.obj D₀) [IsIso ε] :
    Frame ((thP (nlFun γ p X q κ)).res G) d where
  D := D₀
  ne T := (h.1 _ (hV T)).map fun s => G.preimage (inv ε ≫ s)
  τ i {T} σ σ' := ((ε ≫ G.map σ').φ (c.t i) - (ε ≫ G.map σ).φ (c.t i) : (G.obj T).B)
  mem i {T} σ σ' := by
    obtain ⟨φ, -, hu⟩ := c.rep (CommRingCat.of ((G.obj T).B ⧸ (G.obj T).J)) (G.obj T).y (hV T)
    have e := (hu _ (ε ≫ G.map σ').pt).trans (hu _ (ε ≫ G.map σ).pt).symm
    exact Ideal.Quotient.eq.1 (RingHom.congr_fun e (Ideal.Quotient.mk _ (c.t i)))
  add i {T} σ σ' σ'' := by
    change (_ : (G.obj T).B) = (_ - _ : (G.obj T).B) + (_ - _ : (G.obj T).B)
    ring
  nat i {T T'} σ σ' φ := by
    rw [G.map_comp, G.map_comp, ← Category.assoc, ← Category.assoc]
    exact (map_sub (G.map φ).φ _ _).symm
  bij {T} σ y hy := by
    obtain ⟨σ', h1, h2⟩ := h.2 (G.obj T) (ε ≫ G.map σ) y hy
    refine ⟨G.preimage (inv ε ≫ σ'), fun i => ?_, fun τ hτ => G.map_injective ?_⟩
    · have : ε ≫ G.map (G.preimage (inv ε ≫ σ')) = σ' := by simp
      change ((ε ≫ G.map (G.preimage (inv ε ≫ σ'))).φ (c.t i) - _ : (G.obj T).B) = _
      rw [this]
      exact h1 i
    · have e := h2 (ε ≫ G.map τ) hτ
      simp [← e]
end Fr
end GlobalTheory.CompanionTheory.KMVan
namespace GlobalTheory.CompanionTheory.KMVan
section CL
open CrystallineSemistableComparison.Pb.Site
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ}
  {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I} {V V' : X.Opens} {d : ℕ}
end CL
end GlobalTheory.CompanionTheory.KMVan
namespace GlobalTheory.CompanionTheory.KMVan
section TAU
open CrystallineSemistableComparison.Pb.Site
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ}
  {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
theorem inU_top (T : Thick (nlFun γ p X q κ)) : InU (⊤ : X.Opens) T := fun _ _ => trivial
def evT (T : Thick (nlFun γ p X q κ)) : Γ(X, ⊤) →+* T.B ⧸ T.J := ev T (inU_top T)
end TAU
end GlobalTheory.CompanionTheory.KMVan
namespace GlobalTheory.CompanionTheory.KMVan
section TAU2
open CrystallineSemistableComparison.Pb.Site
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ}
  {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
def lftT (T : Thick (nlFun γ p X q κ)) (f : Γ(X, ⊤)) : T.B :=
  Function.surjInv Ideal.Quotient.mk_surjective (evT T f)
def tau (n : ℕ) (f : Γ(X, ⊤)) (T : Thick (nlFun γ p X q κ)) : T.B := lftT T f ^ n
end TAU2
end GlobalTheory.CompanionTheory.KMVan


