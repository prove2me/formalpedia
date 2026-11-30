-- Prove2me | Definitions.hex_25.hex_47.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T01:18:58.795196+00:00
-- url     : https://prove2.me/theorems/25472d0b-582f-5710-80f2-212133073288
-- title:
--   Toroidal Compactification
-- statement:
--   Definitions and structural lemmas for Toroidal Compactification, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ToroidalCompactification.lean

import Mathlib
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Theorems.hex_be.hex_51.Thm_GlobalTheory_DeRham_GrpMor_pull_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_3c.hex_54.Thm_GlobalTheory_DeRham_push_apply
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.LogKS
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.LogDR
section Nabla
variable {R : Type} [CommRing R]
def derHom (D : Derivation ℤ R R) : R →+* DualNumber R where
  toFun r := TrivSqZeroExt.inl r + TrivSqZeroExt.inr (D r)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [mul_comm]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
theorem derHom_apply (D : Derivation ℤ R R) (r : R) :
    derHom D r = TrivSqZeroExt.inl r + TrivSqZeroExt.inr (D r) := rfl
variable (A : Over (Sp R)) [GrpObj A]
theorem derMor (D : Derivation ℤ R R) :
    GrpMor (dp0 R) (𝟙 _) A (epsDP R) (epsRed R) A (derHom D) (𝟙 _) (Over.Hom.left (𝟙 A)) :=
  GrpMor.of_hom (isDPMorphism_of_eq_bot _ rfl _ _)
    (by
      rw [← Cris.spMap_comp, show (TrivSqZeroExt.fstHom R R R).toRingHom.comp (derHom D) = RingHom.id R from
        RingHom.ext fun r ↦ by simp [derHom_apply]]
      exact (Cris.spMap_id R).symm) (𝟙 A)
variable {A}
def IsNabla (D : Derivation ℤ R R) (h k : HdR A) : Prop :=
  ∃ d : Crys (epsDP R) (epsRed R) A, (derMor A D).Corr h d ∧
    ∀ c : primDR A, d ((constMor A).pull c) = TrivSqZeroExt.inl (h c) + TrivSqZeroExt.inr (k c)
variable {D : Derivation ℤ R R}
theorem IsNabla.push {B : Over (Sp R)} [GrpObj B] {h k : HdR A} (e : IsNabla D h k) (f : A ⟶ B) [IsMonHom f] :
    IsNabla D (push (dp0 R) (𝟙 _) f h) (push (dp0 R) (𝟙 _) f k) := by
  obtain ⟨d, a, b⟩ := e
  refine ⟨DeRham.push _ _ f d, GrpMor.Corr.push (derMor B D) f f (by simp) a, fun c ↦ ?_⟩
  have m := (homMor (dp0 R) (𝟙 _) f).comp (constMor A)
  have e1 : primPull _ _ f ((constMor B).pull c) = m.pull c :=
    GrpMor.pull_pull (constMor B) (homMor _ _ f) m (fun _ ↦ rfl) (by simp) c
  have e2 : (constMor A).pull (primPull _ _ f c) = m.pull c :=
    GrpMor.pull_pull (homMor _ _ f) (constMor A) m (fun _ ↦ rfl) rfl c
  rw [push_apply, push_apply, push_apply, e1, ← e2, b]
end Nabla
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X : Scheme.{0}}
structure Chart (t : SAB H X) (V : X.Opens) where

  U : X.affineOpens

  S : Type
  [ring : CommRing S]
  [alg : Algebra Γ(X, U.1) S]
  isOpenImmersion : IsOpenImmersion (spMap (algebraMap Γ(X, U.1) S) ≫ chart U)
  range : Set.range (spMap (algebraMap Γ(X, U.1) S) ≫ chart U :) = (U.1 ⊓ V : X.Opens)

  A : Over (Sp S)
  [grp : GrpObj A]

  φ : A.left ⟶ t.G.left
  cart : IsGrpPullback A t.G (spMap (algebraMap Γ(X, U.1) S) ≫ chart U) φ
attribute [instance] Chart.ring Chart.alg Chart.grp
variable {t : SAB H X} {V : X.Opens}
namespace Chart
variable (c : Chart t V)
def HasImage (h : HdR c.A) (v : Sp (DualNumber Γ(X, c.U.1)) ⟶ t.G.left) : Prop :=
  ∃ w : epsR c.S ⟶ c.A, w.left ≫ c.φ = spMap (dualMap (algebraMap Γ(X, c.U.1) c.S)) ≫ v ∧ IsLieImage h w
def coLie (ψ : LinearMap.BilinForm c.S (HdR c.A)) : Submodule Γ(X, c.U.1) (HdR c.A) where
  carrier := {f | f ∈ Fil c.A ∧ ∀ h v, IsTanAtG t (chart c.U) v → c.HasImage h v →
    ψ f h ∈ Set.range (algebraMap Γ(X, c.U.1) c.S)}
  zero_mem' := ⟨zero_mem _, fun h v _ _ ↦ ⟨0, by simp⟩⟩
  add_mem' := fun {f g} hf hg ↦ ⟨add_mem hf.1 hg.1, fun h v a b ↦ by
    obtain ⟨r, hr⟩ := hf.2 h v a b
    obtain ⟨s, hs⟩ := hg.2 h v a b
    exact ⟨r + s, by simp [hr, hs]⟩⟩
  smul_mem' := fun r f hf ↦ by
    rw [← algebraMap_smul c.S r f]
    refine ⟨Submodule.smul_mem _ _ hf.1, fun h v a b ↦ ?_⟩
    obtain ⟨s, hs⟩ := hf.2 h v a b
    exact ⟨r * s, by rw [map_smul, LinearMap.smul_apply, map_mul, hs, smul_eq_mul]⟩
end Chart
def IsCanLattice {K : Type} [CommRing K] (s : X ⟶ Sp K) (c : Chart t V) (L : Submodule Γ(X, c.U.1) (HdR c.A)) : Prop :=
  Module.Finite Γ(X, c.U.1) L ∧ Module.Projective Γ(X, c.U.1) L ∧ Submodule.span c.S (L : Set (HdR c.A)) = ⊤ ∧
  (∃ ψ : LinearMap.BilinForm c.S (HdR c.A), IsPolForm (dp0 c.S) (𝟙 _) c.A (t.PP.L.pull c.φ) ψ ∧
    (∀ x, x ∈ L ↔ ∀ y ∈ L, ψ x y ∈ Set.range (algebraMap Γ(X, c.U.1) c.S)) ∧
    (∀ x, x ∈ c.coLie ψ ↔ x ∈ L ∧ x ∈ Fil c.A) ∧ ∀ x ∈ c.coLie ψ, ∀ y ∈ c.coLie ψ, ψ x y = 0) ∧
  (∀ h ∈ L, ∃ v, IsTanAtG t (chart c.U) v ∧ c.HasImage h v) ∧
  (∀ v, IsTanAtG t (chart c.U) v → ∃ h ∈ L, c.HasImage h v) ∧
  (∀ D ∈ logDer s (Scheme.IdealSheafData.vanishingIdeal V.compl) c.U, ∃ D' : Derivation ℤ c.S c.S,
    (∀ r, D' (algebraMap Γ(X, c.U.1) c.S r) = algebraMap Γ(X, c.U.1) c.S (D r)) ∧
      ∀ h ∈ L, ∃ k ∈ L, IsNabla D' h k) ∧
  ∀ (a : 𝓞 E) (f : c.A ⟶ c.A) [IsMonHom f], f.left ≫ c.φ = c.φ ≫ (t.act.act a).left →
    ∀ h ∈ L, push (dp0 c.S) (𝟙 _) f h ∈ L
def IsCanExt {K : Type} [CommRing K] (s : X ⟶ Sp K)
    (L : ∀ c : Chart t V, Submodule Γ(X, c.U.1) (HdR c.A)) : Prop :=
  (∀ c, IsCanLattice s c (L c)) ∧
    ∀ c c' : Chart t V, c'.U.1 ≤ c.U.1 → ∀ (σ : c.S →+* c'.S) (q : c'.A.left ⟶ c.A.left)
      (m : GrpMor (dp0 c.S) (𝟙 _) c.A (dp0 c'.S) (𝟙 _) c'.A σ (spMap σ) q), q ≫ c.φ = c'.φ →
      L c' = Submodule.span Γ(X, c'.U.1) {h' | ∃ h ∈ L c, m.Corr h h'}
end GlobalTheory.LogDR
namespace GlobalTheory.Published
open GlobalTheory.LogDR
def DeRhamCanonicalExtension : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H), 1 ≤ Dw.p + Dw.q →
    ∀ (l : Level H) (Xo : Moduli Dw l) (c : Coeff l),
      ∃ Y : Model Xo c (RingHom.id c.F),
        SmoothOfRelativeDimension Dw.dim Y.s ∧ ReciprocityTheory.AnForm.R.FinalTheorems.Snc (boundary Y) ∧
          HasLogKS Y.t Y.s (interior Y) ∧
          ∃ L : ∀ ch : Chart Y.t (interior Y), Submodule Γ(Y.X, ch.U.1) (HdR ch.A), IsCanExt Y.s L
end GlobalTheory.Published


