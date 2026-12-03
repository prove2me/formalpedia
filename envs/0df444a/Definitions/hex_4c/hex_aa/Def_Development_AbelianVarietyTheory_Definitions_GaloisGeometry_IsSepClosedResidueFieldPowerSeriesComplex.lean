-- Prove2me | Definitions.hex_4c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsSepClosedResidueFieldPowerSeriesComplex
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsSepClosedResidueFieldPowerSeriesComplex
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T23:19:47.153173+00:00
-- url     : https://prove2.me/theorems/4caa2b74-6b22-5a14-8422-2220c3af32dd
-- title:
--   Is Sep Closed Residue Field Power Series Complex
-- statement:
--   Definitions and structural lemmas for Is Sep Closed Residue Field Power Series Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsSepClosedResidueFieldPowerSeriesComplex.lean

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
namespace GlobalTheory.NCyc
structure StrictLoc (X : Scheme.{0}) (x : X) where

  A : Type
  [ring : CommRing A]
  [isLocal : IsLocalRing A]

  φ : X.presheaf.stalk x →+* A
  isStrictHenselisation : IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsStrictHenselisation φ
attribute [instance] StrictLoc.ring StrictLoc.isLocal
namespace StrictLoc
variable {X : Scheme.{0}} {x : X}
abbrev scheme (L : StrictLoc X x) : Scheme.{0} := Spec (CommRingCat.of L.A)
def toX (L : StrictLoc X x) : L.scheme ⟶ X :=
  Spec.map (CommRingCat.ofHom L.φ) ≫ X.fromSpecStalk x
def ofStrictlyHenselian (R : Type) [CommRing R] [HenselianLocalRing R] [IsSepClosed (ResidueField R)] :
    StrictLoc (Spec (CommRingCat.of R)) (closedPoint R) where
  A := R
  φ := (stalkClosedPointIso (CommRingCat.of R)).hom.hom
  isStrictHenselisation := by
    have hb : Function.Bijective (stalkClosedPointIso (CommRingCat.of R)).hom.hom :=
      ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance)
    refine ⟨inferInstance, inferInstance, ?_, ?_⟩
    · refine ⟨fun a ha => ?_⟩
      have := ha.map (RingEquiv.ofBijective _ hb).symm
      rwa [show (RingEquiv.ofBijective _ hb).symm ((stalkClosedPointIso (CommRingCat.of R)).hom.hom a) = a from
        (RingEquiv.ofBijective _ hb).symm_apply_apply a] at this
    · exact MorphismProperty.le_ind _ _ (RingHom.Etale.of_bijective hb)
end StrictLoc
def SpecialPoint {O : Type} [CommRing O] [IsLocalRing O] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of O)) : Type :=
  {x : X // p x = closedPoint O}
section Milnor
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable {O : Type} [CommRing O] (K : Type) [Field K] [Algebra O K]
abbrev gfib {T : Scheme.{0}} (g : T ⟶ Spec (CommRingCat.of O)) : Scheme.{0} := GlobalTheory.Et.fibre g (algebraMap O K)
def gfibAut {T : Scheme.{0}} (g : T ⟶ Spec (CommRingCat.of O)) (σ : K ≃ₐ[O] K) : gfib K g ⟶ gfib K g :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (σ : K →+* K))) (by
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, pullback.condition]
    congr 3
    ext a
    simp)
@[reassoc] theorem gfibAut_fst {T : Scheme.{0}} (g : T ⟶ Spec (CommRingCat.of O)) (σ : K ≃ₐ[O] K) :
    gfibAut K g σ ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
@[reassoc] theorem gfibAut_snd {T : Scheme.{0}} (g : T ⟶ Spec (CommRingCat.of O)) (σ : K ≃ₐ[O] K) :
    gfibAut K g σ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (σ : K →+* K)) :=
  pullback.lift_snd _ _ _
theorem gfibAut_one {T : Scheme.{0}} (g : T ⟶ Spec (CommRingCat.of O)) : gfibAut K g 1 = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [gfibAut_fst, Category.id_comp]
  · have h : CommRingCat.ofHom ((1 : K ≃ₐ[O] K) : K →+* K) = 𝟙 _ := by ext a; rfl
    rw [gfibAut_snd, h, Spec.map_id, Category.id_comp, Category.comp_id]
theorem gfibAut_mul {T : Scheme.{0}} (g : T ⟶ Spec (CommRingCat.of O)) (σ τ : K ≃ₐ[O] K) :
    gfibAut K g (σ * τ) = gfibAut K g σ ≫ gfibAut K g τ := by
  apply pullback.hom_ext
  · rw [Category.assoc, gfibAut_fst, gfibAut_fst, gfibAut_fst]
  · have h : CommRingCat.ofHom ((σ * τ : K ≃ₐ[O] K) : K →+* K) =
        CommRingCat.ofHom (τ : K →+* K) ≫ CommRingCat.ofHom (σ : K →+* K) := by ext a; rfl
    rw [Category.assoc, gfibAut_snd, gfibAut_snd, gfibAut_snd_assoc, h, Spec.map_comp]
def gfibRep {T : Scheme.{0}} (g : T ⟶ Spec (CommRingCat.of O)) (n : ℕ) :
    Representation R (K ≃ₐ[O] K) (GlobalTheory.Et.H R n (gfib K g)) where
  toFun σ := GlobalTheory.Et.pull R n (gfibAut K g σ)
  map_one' := by rw [gfibAut_one, GlobalTheory.Et.pull_id]; rfl
  map_mul' σ τ := by rw [gfibAut_mul, GlobalTheory.Et.pull_comp]; rfl
def gfibMap {T T' : Scheme.{0}} {g : T ⟶ Spec (CommRingCat.of O)} {g' : T' ⟶ Spec (CommRingCat.of O)} (u : T ⟶ T')
    (hu : u ≫ g' = g) : gfib K g ⟶ gfib K g' :=
  pullback.lift (pullback.fst _ _ ≫ u) (pullback.snd _ _) (by rw [Category.assoc, hu, pullback.condition])
@[reassoc] theorem gfibMap_fst {T T' : Scheme.{0}} {g : T ⟶ Spec (CommRingCat.of O)} {g' : T' ⟶ Spec (CommRingCat.of O)}
    (u : T ⟶ T') (hu : u ≫ g' = g) : gfibMap K u hu ≫ pullback.fst _ _ = pullback.fst _ _ ≫ u := pullback.lift_fst _ _ _
@[reassoc] theorem gfibMap_snd {T T' : Scheme.{0}} {g : T ⟶ Spec (CommRingCat.of O)} {g' : T' ⟶ Spec (CommRingCat.of O)}
    (u : T ⟶ T') (hu : u ≫ g' = g) : gfibMap K u hu ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
theorem gfibMap_id {T : Scheme.{0}} (g : T ⟶ Spec (CommRingCat.of O)) :
    gfibMap K (𝟙 T) (Category.id_comp g) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [gfibMap]
theorem gfibMap_comp {T T' T'' : Scheme.{0}} {g : T ⟶ Spec (CommRingCat.of O)} {g' : T' ⟶ Spec (CommRingCat.of O)}
    {g'' : T'' ⟶ Spec (CommRingCat.of O)} (u : T ⟶ T') (hu : u ≫ g' = g) (v : T' ⟶ T'') (hv : v ≫ g'' = g') :
    gfibMap K (u ≫ v) (by rw [Category.assoc, hv, hu]) = gfibMap K u hu ≫ gfibMap K v hv := by
  apply pullback.hom_ext
  · rw [gfibMap_fst, Category.assoc, gfibMap_fst, gfibMap_fst_assoc]
  · rw [gfibMap_snd, Category.assoc, gfibMap_snd, gfibMap_snd]
def gfibPull {T T' : Scheme.{0}} {g : T ⟶ Spec (CommRingCat.of O)} {g' : T' ⟶ Spec (CommRingCat.of O)} (u : T ⟶ T')
    (hu : u ≫ g' = g) (n : ℕ) : GlobalTheory.Et.H R n (gfib K g') →ₗ[R] GlobalTheory.Et.H R n (gfib K g) :=
  GlobalTheory.Et.pull R n (gfibMap K u hu)
end Milnor
end GlobalTheory.NCyc
namespace GlobalTheory.NCyc
section Stalk
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable {O : Type} [CommRing O] [HenselianLocalRing O] [IsSepClosed (ResidueField O)] (K : Type) [Field K] [Algebra O K]
variable [IsAlgClosed K] [FaithfulSMul O K] [Algebra.IsAlgebraic O K]
variable {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of O))
abbrev milnor [IsSepClosed (ResidueField O)] [IsAlgClosed K] [FaithfulSMul O K] [Algebra.IsAlgebraic O K] {x : X} (L : StrictLoc X x) : Scheme.{0} := gfib K (L.toX ≫ p)
def stalk [IsSepClosed (ResidueField O)] [IsAlgClosed K] [FaithfulSMul O K] [Algebra.IsAlgebraic O K] (n : ℕ) (x : SpecialPoint p) (L : StrictLoc X x.1) : Type 1 := GlobalTheory.Et.H R n (milnor K p L)
instance (n : ℕ) (x : SpecialPoint p) (L : StrictLoc X x.1) : AddCommGroup (stalk R K p n x L) :=
  inferInstanceAs (AddCommGroup (GlobalTheory.Et.H R n (milnor K p L)))
instance (n : ℕ) (x : SpecialPoint p) (L : StrictLoc X x.1) : Module R (stalk R K p n x L) :=
  inferInstanceAs (Module R (GlobalTheory.Et.H R n (milnor K p L)))
def inertia (n : ℕ) (x : SpecialPoint p) (L : StrictLoc X x.1) : Representation R (K ≃ₐ[O] K) (stalk R K p n x L) :=
  gfibRep R K (L.toX ≫ p) n
variable {p} {Y : Scheme.{0}} {q : Y ⟶ Spec (CommRingCat.of O)}
def stalkPull (f : X ⟶ Y) (hf : f ≫ q = p) {x : SpecialPoint p} {y : SpecialPoint q} (L : StrictLoc X x.1)
    (M : StrictLoc Y y.1) (h : L.scheme ⟶ M.scheme) (hh : h ≫ M.toX = L.toX ≫ f) (n : ℕ) :
    stalk R K q n y M →ₗ[R] stalk R K p n x L :=
  gfibPull R K h (by rw [← Category.assoc, hh, Category.assoc, hf]) n
variable (p)
abbrev pushMilnor [IsSepClosed (ResidueField O)] [IsAlgClosed K] [FaithfulSMul O K] [Algebra.IsAlgebraic O K] {X' : Scheme.{0}} (π : X' ⟶ X) {x : X} (L : StrictLoc X x) : Scheme.{0} :=
  gfib K (pullback.snd π L.toX ≫ L.toX ≫ p)
def pushStalk [IsSepClosed (ResidueField O)] [IsAlgClosed K] [FaithfulSMul O K] [Algebra.IsAlgebraic O K] {X' : Scheme.{0}} (π : X' ⟶ X) (n : ℕ) (x : SpecialPoint p) (L : StrictLoc X x.1) : Type 1 :=
  GlobalTheory.Et.H R n (pushMilnor K p π L)
instance {X' : Scheme.{0}} (π : X' ⟶ X) (n : ℕ) (x : SpecialPoint p) (L : StrictLoc X x.1) :
    AddCommGroup (pushStalk R K p π n x L) := inferInstanceAs (AddCommGroup (GlobalTheory.Et.H R n (pushMilnor K p π L)))
instance {X' : Scheme.{0}} (π : X' ⟶ X) (n : ℕ) (x : SpecialPoint p) (L : StrictLoc X x.1) :
    Module R (pushStalk R K p π n x L) := inferInstanceAs (Module R (GlobalTheory.Et.H R n (pushMilnor K p π L)))
def pushInertia {X' : Scheme.{0}} (π : X' ⟶ X) (n : ℕ) (x : SpecialPoint p) (L : StrictLoc X x.1) :
    Representation R (K ≃ₐ[O] K) (pushStalk R K p π n x L) :=
  gfibRep R K (pullback.snd π L.toX ≫ L.toX ≫ p) n
def pushAut {X' : Scheme.{0}} (π : X' ⟶ X) (g : X' ⟶ X') (hg : g ≫ π = π) (n : ℕ) (x : SpecialPoint p)
    (L : StrictLoc X x.1) : pushStalk R K p π n x L →ₗ[R] pushStalk R K p π n x L :=
  gfibPull R K (pullback.map π L.toX π L.toX g (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hg]) (by simp))
    (by rw [← Category.assoc, pullback.lift_snd, Category.comp_id]) n
theorem pushAut_congr {X' : Scheme.{0}} (π : X' ⟶ X) {g g' : X' ⟶ X'} (e : g = g') (hg : g ≫ π = π) (hg' : g' ≫ π = π)
    (n : ℕ) (x : SpecialPoint p) (L : StrictLoc X x.1) : pushAut R K p π g hg n x L = pushAut R K p π g' hg' n x L := by
  subst e; rfl
theorem pushAut_id {X' : Scheme.{0}} (π : X' ⟶ X) (n : ℕ) (x : SpecialPoint p) (L : StrictLoc X x.1) :
    pushAut R K p π (𝟙 _) (Category.id_comp _) n x L = LinearMap.id := by
  unfold pushAut gfibPull
  erw [← GlobalTheory.Et.pull_id, ← gfibMap_id]
  congr 2
  apply pullback.hom_ext <;> simp only [pullback.map, pullback.lift_fst, pullback.lift_snd, Category.comp_id,
    Category.id_comp]
theorem pushAut_comp {X' : Scheme.{0}} (π : X' ⟶ X) (g g' : X' ⟶ X') (hg : g ≫ π = π) (hg' : g' ≫ π = π) (n : ℕ)
    (x : SpecialPoint p) (L : StrictLoc X x.1) :
    pushAut R K p π (g ≫ g') (by rw [Category.assoc, hg', hg]) n x L =
      (pushAut R K p π g hg n x L).comp (pushAut R K p π g' hg' n x L) := by
  unfold pushAut gfibPull
  erw [← GlobalTheory.Et.pull_comp, ← gfibMap_comp]
  congr 2
  apply pullback.hom_ext <;> simp only [pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd,
    pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.comp_id]
def pushAct {X' : Scheme.{0}} (π : X' ⟶ X) {G : Type} [Group G] (ρ : G →* End X') (hρ : ∀ g, ρ g ≫ π = π) (n : ℕ)
    (x : SpecialPoint p) (L : StrictLoc X x.1) : Representation R G (pushStalk R K p π n x L) where
  toFun g := pushAut R K p π (ρ g⁻¹) (hρ _) n x L
  map_one' := by
    rw [pushAut_congr R K p π (show ρ 1⁻¹ = 𝟙 X' by rw [inv_one, map_one]; rfl) _ (Category.id_comp _),
      pushAut_id]
    rfl
  map_mul' g h := by
    rw [pushAut_congr R K p π (show ρ (g * h)⁻¹ = ρ g⁻¹ ≫ ρ h⁻¹ by rw [mul_inv_rev, map_mul]; rfl) _
      (by rw [Category.assoc, hρ, hρ]), pushAut_comp]
    rfl
end Stalk
section Examples
abbrev SpecialPoint.closed (O : Type) [CommRing O] [IsLocalRing O] : SpecialPoint (𝟙 (Spec (CommRingCat.of O))) :=
  ⟨closedPoint O, rfl⟩
example : StrictLoc (Spec (CommRingCat.of ℂ)) (closedPoint ℂ) := by
  haveI : IsSepClosed (ResidueField ℂ) := by
    have e : ℂ ≃+* ResidueField ℂ := RingEquiv.ofBijective (residue ℂ) ⟨(residue ℂ).injective, residue_surjective⟩
    haveI : IsAlgClosed (ResidueField ℂ) := IsAlgClosed.of_ringEquiv ℂ _ e
    infer_instance
  exact StrictLoc.ofStrictlyHenselian ℂ
example (O : Type) [CommRing O] [HenselianLocalRing O] [IsSepClosed (ResidueField O)] (K : Type) [Field K]
    [Algebra O K] [IsAlgClosed K] [FaithfulSMul O K] [Algebra.IsAlgebraic O K] (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] (n : ℕ) : Type 1 :=
  stalk R K (𝟙 (Spec (CommRingCat.of O))) n (SpecialPoint.closed O) (StrictLoc.ofStrictlyHenselian O)
end Examples
end GlobalTheory.NCyc
namespace GlobalTheory.NCyc
theorem henselian_powerSeries_complex : HenselianLocalRing (PowerSeries ℂ) := by
  have : IsAdicComplete (maximalIdeal (PowerSeries ℂ)) (PowerSeries ℂ) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]; infer_instance
  exact { is_henselian := fun f hf a h1 h2 =>
    HenselianRing.is_henselian (I := maximalIdeal (PowerSeries ℂ)) f hf a h1 (h2.map _) }
theorem isSepClosed_residueField_powerSeries_complex : IsSepClosed (ResidueField (PowerSeries ℂ)) := by
  let f : ℂ →+* ResidueField (PowerSeries ℂ) := (residue _).comp PowerSeries.C
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨g, rfl⟩ := residue_surjective y
    refine ⟨PowerSeries.constantCoeff g, ?_⟩
    simp only [f, RingHom.comp_apply]
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton,
      PowerSeries.X_dvd_iff]
    simp
  haveI : IsAlgClosed (ResidueField (PowerSeries ℂ)) :=
    IsAlgClosed.of_ringEquiv ℂ _ (RingEquiv.ofBijective f ⟨f.injective, hs⟩)
  infer_instance
attribute [local instance] henselian_powerSeries_complex isSepClosed_residueField_powerSeries_complex
private theorem __p2m_example_faithfulSMul_powerSeries_complex :
    FaithfulSMul (PowerSeries ℂ) (AlgebraicClosure (FractionRing (PowerSeries ℂ))) := by
  rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq (PowerSeries ℂ) (FractionRing (PowerSeries ℂ))]
  exact (algebraMap (FractionRing (PowerSeries ℂ)) _).injective.comp (IsFractionRing.injective _ _)

private theorem __p2m_example_isAlgebraic_powerSeries_complex :
    Algebra.IsAlgebraic (PowerSeries ℂ) (AlgebraicClosure (FractionRing (PowerSeries ℂ))) :=
  ⟨fun x => (IsFractionRing.isAlgebraic_iff (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) _).2
    (Algebra.IsAlgebraic.isAlgebraic x)⟩
attribute [local instance] __p2m_example_faithfulSMul_powerSeries_complex __p2m_example_isAlgebraic_powerSeries_complex
example : StrictLoc (Spec (CommRingCat.of (PowerSeries ℂ))) (closedPoint (PowerSeries ℂ)) :=
  StrictLoc.ofStrictlyHenselian (PowerSeries ℂ)
example (n : ℕ) : Representation ℤ_[3] (AlgebraicClosure (FractionRing (PowerSeries ℂ)) ≃ₐ[PowerSeries ℂ]
    AlgebraicClosure (FractionRing (PowerSeries ℂ)))
    (stalk ℤ_[3] (AlgebraicClosure (FractionRing (PowerSeries ℂ))) (𝟙 (Spec (CommRingCat.of (PowerSeries ℂ)))) n
      (SpecialPoint.closed _) (StrictLoc.ofStrictlyHenselian (PowerSeries ℂ))) :=
  inertia _ _ _ n _ _
end GlobalTheory.NCyc


