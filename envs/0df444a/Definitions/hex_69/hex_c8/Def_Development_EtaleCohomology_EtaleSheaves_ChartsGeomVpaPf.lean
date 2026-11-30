-- Prove2me | Definitions.hex_69.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_ChartsGeomVpaPf
-- name    : Development_EtaleCohomology_EtaleSheaves_ChartsGeomVpaPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:04:25.496427+00:00
-- url     : https://prove2.me/theorems/69c80a97-6300-56e2-96ce-bdce4028e40e
-- title:
--   Charts Geom Vpa Pf
-- statement:
--   Definitions and structural lemmas for Charts Geom Vpa Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartsGeomVpaPf.lean

import Definitions.hex_bb.hex_48.Def_Development_EtaleCohomology_EtaleSheaves_FibreIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.StandardEtaleChartsIdempotentGluing LateralTheory.E.StdChartsProof
namespace LateralTheory.E.ChartsGeom_vpaPf
variable {A K : Type} [CommRing A] [IsLocalRing A] [Field K] [Algebra A K]
def chartEquiv {Z : Scheme.{0}} {U : Z.Opens} (φ : Γ(Z, U) →+* K) (hi : Function.Injective φ) (B : Subalgebra A K)
    (hr : φ.range = B.toSubring) : Γ(Z, U) ≃+* B :=
  (RingEquiv.ofBijective φ.rangeRestrict ⟨fun a b h => hi (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩).trans
    (RingEquiv.subringCongr hr)
def chartMap {Z : Scheme.{0}} {U : Z.Opens} (hU : IsAffineOpen U) (φ : Γ(Z, U) →+* K) (hi : Function.Injective φ)
    (B : Subalgebra A K) (hr : φ.range = B.toSubring) : Spec (CommRingCat.of B) ⟶ Z :=
  Spec.map (CommRingCat.ofHom (chartEquiv φ hi B hr).toRingHom) ≫ hU.fromSpec
instance {Z : Scheme.{0}} {U : Z.Opens} (hU : IsAffineOpen U) (φ : Γ(Z, U) →+* K) (hi : Function.Injective φ)
    (B : Subalgebra A K) (hr : φ.range = B.toSubring) : IsOpenImmersion (chartMap hU φ hi B hr) := by
  unfold chartMap
  have : IsIso (Spec.map (CommRingCat.ofHom (chartEquiv φ hi B hr).toRingHom)) := by
    have : IsIso (CommRingCat.ofHom (chartEquiv φ hi B hr).toRingHom) :=
      (RingEquiv.toCommRingCatIso (chartEquiv φ hi B hr)).isIso_hom
    infer_instance
  infer_instance
def ChartData {Z : Scheme.{0}} (p : Z ⟶ Spec (CommRingCat.of A)) (B C : Subalgebra A K) (t : K) : Prop :=
  ∃ (U V : Z.Opens) (φU : Γ(Z, U) →+* K) (φV : Γ(Z, V) →+* K) (φW : Γ(Z, U ⊓ V) →+* K),
    IsAffineOpen U ∧ IsAffineOpen V ∧ IsAffineOpen (U ⊓ V) ∧ U ⊔ V = ⊤ ∧
    Function.Injective φU ∧ Function.Injective φV ∧ Function.Injective φW ∧
    φU.range = B.toSubring ∧ φV.range = C.toSubring ∧ φW.range = (AdjoinInv B t).toSubring ∧
    (∀ s, φW (Z.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s) = φU s) ∧
    (∀ s, φW (Z.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op s) = φV s) ∧
    (∀ a : A, φU (p.appLE ⊤ U le_top ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) = algebraMap A K a) ∧
    (∀ a : A, φV (p.appLE ⊤ V le_top ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) = algebraMap A K a)
def GeoData : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] {Z : Scheme.{0}} (p : Z ⟶ Spec (CommRingCat.of A)),
  IL p → AICSch Z →
  ∃ (K : Type) (_ : Field K) (_ : Algebra A K) (B C : Subalgebra A K) (t : K), Charts B C t ∧
    (∀ x ∈ B, x ∈ C → IsIntegral A x) ∧ ChartData p B C t
def CoverOfData : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] (K : Type) [Field K] [Algebra A K]
  {Z : Scheme.{0}} (p : Z ⟶ Spec (CommRingCat.of A)) (B C : Subalgebra A K) (t : K),
    Charts B C t → ChartData p B C t → Cover p B C t
def Overlap : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] (K : Type) [Field K] [Algebra A K]
  {Z : Scheme.{0}} (p : Z ⟶ Spec (CommRingCat.of A)) (B C : Subalgebra A K) (t : K), Charts B C t →
  ∀ (U V : Z.Opens) (φU : Γ(Z, U) →+* K) (φV : Γ(Z, V) →+* K) (φW : Γ(Z, U ⊓ V) →+* K)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V), IsAffineOpen (U ⊓ V) → U ⊔ V = ⊤ →
    ∀ (iU : Function.Injective φU) (iV : Function.Injective φV), Function.Injective φW →
    ∀ (rU : φU.range = B.toSubring) (rV : φV.range = C.toSubring), φW.range = (AdjoinInv B t).toSubring →
    (∀ s, φW (Z.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s) = φU s) →
    (∀ s, φW (Z.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op s) = φV s) →
    ∀ (x : PrimeSpectrum B) (y : PrimeSpectrum C),
      (chartMap hU φU iU B rU).base x = (chartMap hV φV iV C rV).base y ↔
        ∃ Q : PrimeSpectrum (AdjoinInv B t), Restr B t Q B x ∧ Restr B t Q C y
end LateralTheory.E.ChartsGeom_vpaPf


