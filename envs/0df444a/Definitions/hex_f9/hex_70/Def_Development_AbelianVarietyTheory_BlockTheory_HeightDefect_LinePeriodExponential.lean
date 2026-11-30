-- Prove2me | Definitions.hex_f9.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LinePeriodExponential
-- name    : Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LinePeriodExponential
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T10:34:35.729514+00:00
-- url     : https://prove2.me/theorems/f97002cf-299e-4f94-8d74-746873dbb8bf
-- title:
--   Line Period Exponential
-- statement:
--   Definitions and structural lemmas for Line Period Exponential, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/LinePeriodExponential.lean

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CM
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.LogarithmicDifferentialCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
instance factPrime (H : Host E) : Fact H.d.Prime := ⟨H.d_prime⟩
def chi (H : Host E) : DirichletCharacter ℂ H.d := (quadraticChar (ZMod H.d)).ringHomComp (Int.castRingHom ℂ)
def dlogL (H : Host E) : ℝ := (deriv (chi H).LFunction 1 / (chi H).LFunction 1).re
def logOmCurve (H : Host E) : ℝ := Real.eulerMascheroniConstant + Real.log (2 * Real.pi / √H.d) - dlogL H
def logOm (H : Host E) : ℝ := Real.eulerMascheroniConstant + Real.log (2 * Real.pi / rootDiscr E) - dlogL H
def IsLinePeriod {H : Host E} {K : Type} [Field K] [NumberField K] (T : PAT H (Sp (𝓞 K))) (τ : 𝓞 E →+* 𝓞 K)
    (x : ℝ) : Prop :=
  ∃ (F : GenFib T.pol) (h : HermFam K (Fin F.P₀.g → K)), F.IsHerm h ∧ (F.eigLat T.t.act τ).FG ∧
    latRank K (F.eigLat T.t.act τ) = 1 ∧ x = 2 * deg h (F.eigLat T.t.act τ)
variable {H : Host E}
section Curve
variable {R R' : Type} [CommRing R] [CommRing R'] {ω : R} {ω' : R'}
def IsCurveFibre (f : R →+* R') (C : Ell H R ω) (C' : Ell H R' ω') (φ : C'.P.A.left ⟶ C.P.A.left) : Prop :=
  ω' = f ω ∧ IsPolFibre f C.P C'.P φ ∧ (∀ a, (C'.act.act a).left ≫ φ = φ ≫ (C.act.act a).left) ∧
    IsVecOver f φ C.v C'.v
def IsPrincipalAt (C : Ell H R ω) (s : R →+* ℂ) : Prop :=
  ∀ (Q : Out.PolAV (Sp ℂ)) (ψ : Q.A.left ⟶ C.P.A.left), IsPolFibre s C.P Q ψ → ∀ u : HolUnif Q.A Q.L Q.g,
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z, z ∈ u.Λ ↔ ∃ m n : ℤ, z = fun _ => c * (m + n * s ω)
structure IsCurveExp (C : Ell H R ω) (s : R →+* ℂ) (e : ℂ → (Over.mk (spMap s) ⟶ C.P.A)) : Prop where
  add : ∀ z w, e (z + w) = e z * e w
  onto : Function.Surjective e
  ker : ∀ z, e z = 1 ↔ ∃ m n : ℤ, z = m + n * s ω
  hol : IsHolTo Set.univ fun z => (e z).left
end Curve
def HasPeriod {M : Type} [Field M] [NumberField M] {ω : 𝓞 M} (C : Ell H (𝓞 M) ω) (x : ℝ) : Prop :=
  ∃ n : (M →+* ℂ) → ℝ, (∀ s, 0 < n s ∧ ∀ r, IsLieNormSq C.P C.v (s.comp (algebraMap (𝓞 M) M)) r ↔ r = n s) ∧
    x = -meanLog M n
section Family
variable {R : Type} [CommRing R] {ω : R}
structure IsHomFam (C : Ell H R ω) (t : SAB H (Sp R)) {D : Datum H} (L : Submodule (𝓞 E) D.La)
    (φ : L → (C.P.A ⟶ t.G)) : Prop where
  hom : ∀ a, IsMonHom (φ a)
  add : ∀ a b, φ (a + b) = φ a * φ b
  smul : ∀ (s : 𝓞 E) a, φ (s • a) = φ a ≫ t.act.act s
  lin : ∀ (k : OK H) a, C.act.act k ≫ φ a = φ a ≫ t.act.act (k : 𝓞 E)
structure IsPolFam (C : Ell H R ω) (t : SAB H (Sp R)) {D : Datum H} (L : Submodule (𝓞 E) D.La) (ε : ℤˣ)
    (φ : L → (C.P.A ⟶ t.G)) : Prop extends IsHomFam C t L φ where
  lam : ∃ h, IsKForm D ε h ∧ ∀ a b : L, LamEq t.PP.L (φ a) (φ b) C.P.L (C.act.act (h a b)) (𝟙 C.P.A)
end Family
structure IsExp {S : Scheme.{0}} (t : SAB H S) (y : Sp ℂ ⟶ S) (D : Datum H) {g : ℕ} (ty : Fin g → (E →+* ℂ))
    (Pe : D.La →+ (Fin g → ℂ)) (ex : (Fin g → ℂ) → (Over.mk y ⟶ t.G)) : Prop where
  period : IsPeriod D ty Pe
  add : ∀ z w, ex (z + w) = ex z * ex w
  onto : Function.Surjective ex
  ker : ∀ z, ex z = 1 ↔ z ∈ Pe.range
  lin : ∀ (a : 𝓞 E) z, ex (fun k => ty k (a : E) * z k) = ex z ≫ t.act.act a
  hol : IsHolTo Set.univ fun z => (ex z).left
  weil : ∀ (k : ℕ) (a b : D.La) (c : ℂˣ), 0 < k →
    (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (D.EF a b : ℂ) / k) →
    Out.WeilIs t.G t.PP.L k (ex ((k : ℂ)⁻¹ • Pe a)) (ex ((k : ℂ)⁻¹ • Pe b)) (unitOn c)
def IsFamExp {R : Type} [CommRing R] {ω : R} (C : Ell H R ω) (t : SAB H (Sp R)) {D : Datum H}
    (L : Submodule (𝓞 E) D.La) (φ : L → (C.P.A ⟶ t.G)) (s : R →+* ℂ) {g : ℕ} (ty : Fin g → (E →+* ℂ))
    (Pe : D.La →+ (Fin g → ℂ)) (e : ℂ → (Over.mk (spMap s) ⟶ C.P.A))
    (ex : (Fin g → ℂ) → (Over.mk (spMap s) ⟶ t.G)) : Prop :=
  IsCurveExp C s e ∧ IsExp t (spMap s) D ty Pe ex ∧ ∀ (a : L) (z : ℂ), e z ≫ φ a = ex (z • Pe a)
def typeVal (H : Host E) (b : Bool) : ℂ := if b then H.rt0 else -H.rt0
structure LatData {D : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {Pe : D.La →+ (Fin g → ℂ)} (hP : IsPeriod D ty Pe)
    (Λ : ℝ) where
  A : Bool → Datum H
  sigP : (A true).p = 1 ∧ (A true).q = 0
  sigM : (A false).p = 0 ∧ (A false).q = 1
  ψ : ∀ j : Fin D.p ⊕ Fin D.q, (A j.isLeft).La →ₗ[𝓞 E] D.La
  hh : Fin D.p ⊕ Fin D.q → 𝓞 E
  pure : ∀ j a, ψ j a ∈ PureType.lat hP (typeVal H j.isLeft)
  form : ∀ j a b, D.EF (ψ j a) (ψ j b) = (A j.isLeft).EF (hh j • a) b
  span : ∀ x : D.La, ∃ N : ℕ, 0 < N ∧ N • x ∈ ⨆ j, LinearMap.range (ψ j)
  one_le : 1 ≤ Λ
  bound : ∀ j (τ : E →+* ℂ), ‖τ (hh j : E)‖ ≤ Λ ^ 2
namespace LatData
variable {D : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {Pe : D.La →+ (Fin g → ℂ)} {hP : IsPeriod D ty Pe} {Λ : ℝ}
def IsConj (X : LatData hP Λ) : Prop :=
  ∃ κ : (X.A true).La ≃ₗ[𝓞 E] (X.A false).La, ∀ a b, (X.A false).EF (κ a) (κ b) = -(X.A true).EF a b
def IsRealisedBy (X : LatData hP Λ) {K : Type} [Field K] [NumberField K] {ρ : 𝓞 K} {σ₁ : K →+* ℂ}
    (Y : CMObj H K ρ σ₁ D.p D.q) : Prop :=
  σ₁ (ρ : K) = H.rt0 ∧ Y.hh = X.hh ∧
  ∃ (g₁ : Bool → ℕ) (ty₁ : ∀ b, Fin (g₁ b) → (E →+* ℂ)) (Pe₁ : ∀ b, (X.A b).La →+ (Fin (g₁ b) → ℂ))
    (ex₁ : ∀ b, (Fin (g₁ b) → ℂ) → (Over.mk (spMap (σ₁.comp (algebraMap (𝓞 K) K))) ⟶ (Y.A b).t.G))
    (ex : (Fin g → ℂ) → (Over.mk (spMap (σ₁.comp (algebraMap (𝓞 K) K))) ⟶ Y.B.t.G)),
    (∀ b, IsExp (Y.A b).t _ (X.A b) (ty₁ b) (Pe₁ b) (ex₁ b)) ∧ IsExp Y.B.t _ D ty Pe ex ∧
    ∀ j, ∃ M : (Fin (g₁ j.isLeft) → ℂ) →ₗ[ℂ] (Fin g → ℂ), (∀ a, M (Pe₁ _ a) = Pe (X.ψ j a)) ∧
      ∀ z, ex₁ _ z ≫ Y.φ j = ex (M z)
end LatData
section Degree
variable {K : Type} [Field K] [NumberField K]
def IsDegDe (x : KeyIn K) (δ : ℝ) : Prop :=
  ∃ (oa : HeightOneSpectrum (𝓞 K) → ℤ) (nth : (K →+* ℂ) → ℝ),
    (∀ 𝔭, ∃ a M, KeyPow.IsLocalModel x 𝔭 a M ∧ 𝔭.valuation K a = WithZero.exp (-oa 𝔭)) ∧
    (Function.support oa).Finite ∧
    (∀ σ, 0 < nth σ ∧ ∃ (x' : KeyIn ℂ) (nη : ℝ), KeyPB x' x σ ∧ KeyPow.IsArchNorm x' (nth σ) nη) ∧
    δ = (∑ᶠ 𝔭, (oa 𝔭 : ℝ) * Real.log (Ideal.absNorm 𝔭.asIdeal) + (1 / 2) * ∑ σ, Real.log (nth σ)) /
      Module.finrank ℚ K
def IsDegDeOf (P : Out.PolAV (Sp (𝓞 K))) (δ : ℝ) : Prop :=
  ∃ (x : KeyIn K) (φ : x.P.A.left ⟶ P.A.left), IsPolFibre (algebraMap (𝓞 K) K) P x.P φ ∧ IsDegDe x δ
end Degree
end GlobalTheory.IndefiniteRowSideFullHecke.LogarithmicDifferentialCharacter
end


