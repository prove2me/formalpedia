-- Prove2me | Definitions.hex_65.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_CMCurveHermitianForms
-- name    : Development_AbelianVarietyTheory_BlockTheory_HeightDefect_CMCurveHermitianForms
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:55:58.718188+00:00
-- url     : https://prove2.me/theorems/65983382-5b7b-4e80-af10-8e23edfb0bbc
-- title:
--   CMCurve Hermitian Forms
-- statement:
--   Definitions and structural lemmas for CMCurve Hermitian Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/CMCurveHermitianForms.lean

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.CMCurveHermitianForms
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
section Pairings
variable {S : Scheme.{0}} {A B G G' : Over S} [GrpObj A] [GrpObj B] [GrpObj G] [GrpObj G']
def lamPull (L : LB G.left) (f₁ : A ⟶ G) (f₂ : B ⟶ G) : LB (A ⊗ B).left :=
  cubeLB G ![fst A B ≫ f₁, snd A B ≫ f₂] L
def LamEq (L : LB G.left) (f₁ : A ⟶ G) (f₂ : B ⟶ G) (L' : LB G'.left) (g₁ : A ⟶ G') (g₂ : B ⟶ G') : Prop :=
  LBIso (lamPull L f₁ f₂) (lamPull L' g₁ g₂)
def WeilEqAt (k : ℕ) (L : LB G.left) (f₁ : A ⟶ G) (f₂ : B ⟶ G) (L' : LB G'.left) (g₁ : A ⟶ G') (g₂ : B ⟶ G') :
    Prop :=
  ∀ (T : Over S) (x : T ⟶ A) (y : T ⟶ B), x ^ k = 1 → y ^ k = 1 → ∀ c : Γ(T.left, ⊤)ˣ,
    Out.WeilIs G L k (x ≫ f₁) (y ≫ f₂) c ↔ Out.WeilIs G' L' k (x ≫ g₁) (y ≫ g₂) c
def WeilEq (L : LB G.left) (f₁ : A ⟶ G) (f₂ : B ⟶ G) (L' : LB G'.left) (g₁ : A ⟶ G') (g₂ : B ⟶ G') : Prop :=
  ∀ k : ℕ, 0 < k → WeilEqAt k L f₁ f₂ L' g₁ g₂
end Pairings
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
abbrev Zw (H : Host E) : Subalgebra ℤ (𝓞 E) := Algebra.adjoin ℤ ({H.w0} : Set (𝓞 E))
def wz (H : Host E) : Zw H := ⟨H.w0, Algebra.self_mem_adjoin_singleton ℤ H.w0⟩
structure CMCurve (H : Host E) (R : Type) [CommRing R] (ω : R) where

  P : Out.PolAV (Sp R)
  dim : P.g = 1

  act : OAct (Zw H) P.A

  v : epsR R ⟶ P.A
  basis : IsLieBasis (G := P.A) ![v]
  eigen : (v ≫ act.act (wz H)).left = spMap (epsScaleR ω) ≫ v.left
variable {H : Host E}
structure IsPrincipal {S : Scheme.{0}} (t : SAB H S) : Prop where
  proper : IsProper t.G.hom
  ample : Out.RelAmple t.G t.PP.L
  ktriv : Out.KTriv t.G t.PP.L
def SigAt (H : Host E) (p q : ℕ) {S : Scheme.{0}} {G : Over S} [GrpObj G] (act : OAct (𝓞 E) G)
    {k : Type} [Field k] (x : Sp k ⟶ S) (ρ : k) : Prop :=
  ∀ τ : 𝓞 E →+* k, (τ H.rt = ρ → LieMult act x τ p) ∧ (τ H.rt ≠ ρ → LieMult act x τ q)
def HasSig (H : Host E) (p q : ℕ) {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] (act : OAct (𝓞 E) G)
    (ρ : R) : Prop :=
  ρ ^ 2 = -(H.d : R) ∧
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (β : R →+* k), SigAt H p q act (spMap β) (β ρ)
def herm (D : Datum H) (x y : D.La) : Zw H :=
  ((D.EF (H.w0 • x) y - D.EF x y : ℤ) : Zw H) + ((D.EF x y : ℤ) : Zw H) * wz H
open Classical in

def posSign (D : Datum H) : ℤˣ := if (0 < H.rt0.im ↔ D.q = 0) then 1 else -1
structure IsTensorMap {R : Type} [CommRing R] {ω : R} (C : CMCurve H R ω) {La : Type} [AddCommGroup La]
    [Module (𝓞 E) La] (h : La → La → Zw H) (t : SAB H (Sp R)) (φ : La → (C.P.A ⟶ t.G)) : Prop where
  hom : ∀ x, IsMonHom (φ x)
  add : ∀ x y, φ (x + y) = φ x * φ y
  lin : ∀ (a : 𝓞 E) x, φ (a • x) = φ x ≫ t.act.act a
  bal : ∀ (b : Zw H) x, φ ((b : 𝓞 E) • x) = C.act.act b ≫ φ x

  onto : ∀ (T : Over (Sp R)) (y : T ⟶ t.G), ∃ (n : ℕ) (x : Fin n → La) (c : Fin n → (T ⟶ C.P.A)),
    y = (List.ofFn fun i => c i ≫ φ (x i)).prod

  inj : ∀ (T : Over (Sp R)) (n : ℕ) (x : Fin n → La) (c : Fin n → (T ⟶ C.P.A)),
    (List.ofFn fun i => c i ≫ φ (x i)).prod = 1 →
      ∀ ℓ : La →ₗ[Zw H] Zw H, (List.ofFn fun i => c i ≫ C.act.act (ℓ (x i))).prod = 1

  pol : ∀ x y, LamEq t.PP.L (φ x) (φ y) C.P.L (C.act.act (h x y)) (𝟙 C.P.A)
def IsTensorSgn (ε : ℤˣ) (D : Datum H) {R : Type} [CommRing R] {ω : R} (C : CMCurve H R ω)
    (t : SAB H (Sp R)) : Prop :=
  ∃ φ : D.La → (C.P.A ⟶ t.G), IsTensorMap C (fun x y => (((ε : ℤ) : Zw H)) * herm D x y) t φ
def IsTensor (D : Datum H) {R : Type} [CommRing R] {ω : R} (C : CMCurve H R ω) (t : SAB H (Sp R)) : Prop :=
  IsTensorSgn (posSign D) D C t
example (D : Datum H) {S : Scheme.{0}} {G : Over S} [GrpObj G] (act : OAct (𝓞 E) G) {k : Type} [Field k]
    (x : Sp k ⟶ S) (ρ : k) : SigAt H D.p D.q act x ρ ↔ DetCond D act x ρ := Iff.rfl
example (D : Datum H) (x : D.La) : herm D x x = ((D.EF (H.w0 • x) x : ℤ) : Zw H) := by
  simp [herm, D.alt]
end GlobalTheory.IndefiniteRowSideFullHecke.CMCurveHermitianForms


