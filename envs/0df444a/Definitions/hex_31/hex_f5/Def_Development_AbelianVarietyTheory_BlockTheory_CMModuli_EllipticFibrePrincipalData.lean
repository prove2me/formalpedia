-- Prove2me | Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_EllipticFibrePrincipalData
-- name    : Development_AbelianVarietyTheory_BlockTheory_CMModuli_EllipticFibrePrincipalData
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T10:39:14.56663+00:00
-- url     : https://prove2.me/theorems/31f53483-98f7-4723-824c-0c215e60ae4e
-- title:
--   Elliptic Fibre Principal Data
-- statement:
--   Definitions and structural lemmas for Elliptic Fibre Principal Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/EllipticFibrePrincipalData.lean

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory.CM
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
instance (H : Host E) : Fact H.d.Prime := ⟨H.d_prime⟩
def chi (H : Host E) : DirichletCharacter ℂ H.d :=
  (quadraticChar (ZMod H.d)).ringHomComp (Int.castRingHom ℂ)
def logOm (H : Host E) : ℝ :=
  Real.eulerMascheroniConstant + Real.log (2 * Real.pi / rootDiscr E) -
    (deriv (DirichletCharacter.LFunction (chi H)) 1 / DirichletCharacter.LFunction (chi H) 1).re
def IsLogOmEta (H : Host E) (x : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : ClassGroup (𝓞 K) → ℍ),
    Module.finrank ℚ K = 2 ∧ (∃ r : K, r ^ 2 = -(H.d : K)) ∧ (∀ C, IsIdealClassPoint σ C (τ C)) ∧
    x = (∑ C, Real.log (4 * Real.pi * (τ C).im * ‖ModularForm.eta (τ C)‖ ^ 4)) / classNumber K -
      Real.log (rootDiscr E / √H.d)
structure IsEllFibre {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {ω : R} {ω' : R'} (C : Ell H R ω)
    (C' : Ell H R' ω') (φ : C'.P.A.left ⟶ C.P.A.left) : Prop where
  val : ω' = f ω
  fib : IsPolFibre f C.P C'.P φ
  act : ∀ a, (C'.act.act a).left ≫ φ = φ ≫ (C.act.act a).left
  vec : IsVecOver f φ C.v C'.v
def IsPrincipalAt {R : Type} [CommRing R] {ω : R} (C : Ell H R ω) (s : R →+* ℂ) : Prop :=
  ∀ (Q : Out.PolAV (Sp ℂ)) (ψ : Q.A.left ⟶ C.P.A.left), IsPolFibre s C.P Q ψ → ∀ u : HolUnif Q.A Q.L Q.g,
    ∃ c : ℂ, c ≠ 0 ∧ PureType.IsQuadLattice u.Λ H.d c
variable {K : Type} [Field K] [NumberField K]
def IsLogPeriod {ω : 𝓞 K} (C : Ell H (𝓞 K) ω) (x : ℝ) : Prop :=
  ∃ n : (K →+* ℂ) → ℝ, (∀ s, 0 < n s ∧ IsLieNormSq C.P C.v (s.comp (algebraMap (𝓞 K) K)) (n s)) ∧ x = -meanLog K n
def HasPeriod {ω : 𝓞 K} (C : Ell H (𝓞 K) ω) : Prop :=
  IsLogPeriod C (logOm H + Real.log (rootDiscr E / √H.d))
def wSide (H : Host E) (lin : Bool) : OK H := if lin then wK H else 1 - wK H
def kForm (D : Datum H) (ε : ℤˣ) (lin : Bool) (x y : D.La) : OK H :=
  (((ε : ℤ) * (D.EF (H.w0 • x) y - D.EF x y) : ℤ) : OK H) + (((ε : ℤ) * D.EF x y : ℤ) : OK H) * wSide H lin
def IsPrincipalDatum (D : Datum H) : Prop :=
  D.p = 1 ∧ D.q = 0 ∧ ∃ (I : Ideal (𝓞 E)) (emb : D.La →ₗ[𝓞 E] E),
    I ⊔ I.map (H.bar : 𝓞 E →+* 𝓞 E) = ⊤ ∧ Function.Injective emb ∧
    (∀ z : E, z ∈ LinearMap.range emb ↔ ∀ a ∈ I, ∃ b : 𝓞 E, (b : E) = (a : E) * z) ∧
    ∀ x y, (D.EF x y : ℝ) = 2 / √H.d *
      ∑ τ ∈ Finset.univ.filter (fun τ : E →+* ℂ => τ (H.rt : E) = H.rt0), (τ (emb x) * starRingEnd ℂ (τ (emb y))).im
def IsConjDatum (D D' : Datum H) : Prop :=
  D'.p = D.q ∧ D'.q = D.p ∧ ∃ e : D.La ≃ₗ[𝓞 E] D'.La, ∀ x y, D'.EF (e x) (e y) = -D.EF x y
def IsLineLog (T : PAT H (Sp (𝓞 K))) (τ : 𝓞 E →+* 𝓞 K) (x : ℝ) : Prop :=
  ∃ (F : GenFib T.pol) (h : HermFam K (Fin F.P₀.g → K)), F.IsHerm h ∧ (F.eigLat T.t.act τ).FG ∧
    latRank K (F.eigLat T.t.act τ) = 1 ∧ x = 2 * deg h (F.eigLat T.t.act τ)
def IsLogOmAt (H : Host E) (σ₁ : K →+* ℂ) (τ : 𝓞 E →+* 𝓞 K) (x : ℝ) : Prop :=
  σ₁ (τ H.rt : K) = H.rt0 ∧
  ∃ (ω : 𝓞 K) (C : Ell H (𝓞 K) ω) (D : Datum H) (ε : ℤˣ) (T : PAT H (Sp (𝓞 K))),
    2 * σ₁ (ω : K) = 1 + H.rt0 ∧ IsPrincipalAt C (σ₁.comp (algebraMap (𝓞 K) K)) ∧ IsPrincipalDatum D ∧
    Nonempty (IsTen C D (kForm D ε true) T) ∧ IsLineLog T τ x
structure IsHomFam {R : Type} [CommRing R] {ω : R} (C : Ell H R ω) (t : SAB H (Sp R)) {D : Datum H}
    (L : Submodule (𝓞 E) D.La) (ε : ℤˣ) (lin : Bool) (φ : L → (C.P.A ⟶ t.G)) : Prop where
  hom : ∀ a, IsMonHom (φ a)
  add : ∀ a b, φ (a + b) = φ a * φ b
  smul : ∀ (s : 𝓞 E) a, φ (s • a) = φ a ≫ t.act.act s
  side : ∀ a, C.act.act (wSide H lin) ≫ φ a = φ a ≫ t.act.act H.w0
  lam : ∀ a b : L, LamEq t.PP.L (φ a) (φ b) C.P.L (C.act.act (kForm D ε lin a b)) (𝟙 C.P.A)
structure IsExp {S : Scheme.{0}} (t : SAB H S) (y : Sp ℂ ⟶ S) (D : Datum H) {g : ℕ} (ty : Fin g → (E →+* ℂ))
    (Pe : D.La →+ (Fin g → ℂ)) (ex : (Fin g → ℂ) → (Over.mk y ⟶ t.G)) : Prop where
  period : IsPeriod D ty Pe
  add : ∀ z w, ex (z + w) = ex z * ex w
  onto : Function.Surjective ex
  ker : ∀ z, ex z = 1 ↔ z ∈ Pe.range
  lin : ∀ (a : 𝓞 E) z, ex (fun k => ty k (a : E) * z k) = ex z ≫ t.act.act a
  hol : IsHolTo Set.univ (fun z => (ex z).left)
  diff : ∀ w, ∃! v : epsPt y ⟶ t.G, IsDerivAt0 (fun z => (ex z).left) w v.left
  diff_onto : ∀ v : epsPt y ⟶ t.G, spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫ v.left = (ex 0).left →
    ∃! w, IsDerivAt0 (fun z => (ex z).left) w v.left
  weil : ∀ (n : ℕ) (a b : D.La) (c : ℂˣ), 0 < n →
    (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (D.EF a b : ℂ) / n) →
    Out.WeilIs t.G t.PP.L n (ex ((n : ℂ)⁻¹ • Pe a)) (ex ((n : ℂ)⁻¹ • Pe b)) (unitOn c)
def IsExpOfFam {R : Type} [CommRing R] {ω : R} (C : Ell H R ω) (t : SAB H (Sp R)) {D : Datum H}
    {L : Submodule (𝓞 E) D.La} (φ : L → (C.P.A ⟶ t.G)) (s : R →+* ℂ) {g : ℕ} (Pe : D.La →+ (Fin g → ℂ))
    (ex : (Fin g → ℂ) → (Over.mk (spMap s) ⟶ t.G)) : Prop :=
  ∃ (Q : Out.PolAV (Sp ℂ)) (ψ : Q.A.left ⟶ C.P.A.left) (u : HolUnif Q.A Q.L Q.g) (c : ℂ),
    IsPolFibre s C.P Q ψ ∧ c ≠ 0 ∧ PureType.IsQuadLattice u.Λ H.d c ∧
    ∀ (a : L) (z : ℂ), (u.ex fun _ => c * z).left ≫ ψ ≫ (φ a).left = (ex (z • Pe a)).left
structure IsLatData (D₁ D₂ D : Datum H) {p q : ℕ} (lp : Fin p → (D₁.La →ₗ[𝓞 E] D.La))
    (lm : Fin q → (D₂.La →ₗ[𝓞 E] D.La)) (hp : Fin p → 𝓞 E) (hm : Fin q → 𝓞 E) (La : ℝ) : Prop where
  sig₁ : D₁.p = 1 ∧ D₁.q = 0
  sig₂ : D₂.p = 0 ∧ D₂.q = 1
  sig : D.p = p ∧ D.q = q
  inj : Function.Injective fun x : (Fin p → D₁.La) × (Fin q → D₂.La) => ∑ j, lp j (x.1 j) + ∑ j, lm j (x.2 j)
  span : ∀ z : D.La, ∃ n : ℕ, 0 < n ∧ ∃ (x : Fin p → D₁.La) (y : Fin q → D₂.La),
    n • z = ∑ j, lp j (x j) + ∑ j, lm j (y j)
  orth : ∀ i j x y, D.EF (lp i x) (lm j y) = 0
  pos : ∀ x : Fin p → D₁.La, x ≠ 0 → 0 < H.rt0.im * D.EF (H.w0 • ∑ j, lp j (x j)) (∑ j, lp j (x j))
  neg : ∀ y : Fin q → D₂.La, y ≠ 0 → H.rt0.im * D.EF (H.w0 • ∑ j, lm j (y j)) (∑ j, lm j (y j)) < 0
  LocFacts₂ : ∀ j x y, D.EF (lp j x) (lp j y) = D₁.EF (hp j • x) y
  formM : ∀ j x y, D.EF (lm j x) (lm j y) = D₂.EF (hm j • x) y
  boundP : ∀ j (τ : E →+* ℂ), √‖τ (hp j : E)‖ ≤ La
  boundM : ∀ j (τ : E →+* ℂ), √‖τ (hm j : E)‖ ≤ La
def IsPointOf {D₁ D₂ D : Datum H} {p q : ℕ} (lp : Fin p → (D₁.La →ₗ[𝓞 E] D.La))
    (lm : Fin q → (D₂.La →ₗ[𝓞 E] D.La)) {g : ℕ} (ty : Fin g → (E →+* ℂ)) (Pe : D.La →+ (Fin g → ℂ)) : Prop :=
  IsTypeFn H D.p D.q ty ∧ ∃ hP : IsPeriod D ty Pe,
    (∀ j x, lp j x ∈ PureType.lat hP H.rt0) ∧ ∀ j y, lm j y ∈ PureType.lat hP (-H.rt0)
def IsThetaDegOn (x : KeyIn K) (δ : ℝ) : Prop :=
  ∃ (oa : HeightOneSpectrum (𝓞 K) → ℤ) (nth : (K →+* ℂ) → ℝ),
    (∀ 𝔭, ∃ (a : K) (M : Matrix (Fin x.P.g) (Fin x.P.g) K), KeyPow.IsLocalModel x 𝔭 a M ∧
      𝔭.valuation K a = WithZero.exp (-oa 𝔭)) ∧ (Function.support oa).Finite ∧
    (∀ σ, 0 < nth σ ∧ ∃ (x' : KeyIn ℂ) (nη : ℝ), KeyPB x' x σ ∧ KeyPow.IsArchNorm x' (nth σ) nη) ∧
    δ = ((∑ σ, Real.log (nth σ)) / 2 + ∑ᶠ 𝔭, (oa 𝔭 : ℝ) * Real.log (Ideal.absNorm 𝔭.asIdeal)) / Module.finrank ℚ K
def IsThetaDeg (P : Out.PolAV (Sp (𝓞 K))) (δ : ℝ) : Prop :=
  ∃ (x : KeyIn K) (φ : x.P.A.left ⟶ P.A.left), IsPolFibre (algebraMap (𝓞 K) K) P x.P φ ∧ IsThetaDegOn x δ
end GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData
end


