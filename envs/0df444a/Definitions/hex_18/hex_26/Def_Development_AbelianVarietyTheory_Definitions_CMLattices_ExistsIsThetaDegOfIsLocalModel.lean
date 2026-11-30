-- Prove2me | Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
-- name    : Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T10:40:35.057548+00:00
-- url     : https://prove2.me/theorems/1826f646-39f8-49c2-a9da-15c8484071e6
-- title:
--   Exists Is Theta Deg Of Is Local Model
-- statement:
--   Definitions and structural lemmas for Exists Is Theta Deg Of Is Local Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/CMLattices/ExistsIsThetaDegOfIsLocalModel.lean

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_e1.hex_24.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsIsKroneckerCharOfDiscr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_76.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsCyclotomicExtensionCyclotomicField28
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_fd.hex_47.Thm_GlobalTheory_PureType_lat_eq_top
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.CM
abbrev HomExtDvr : Prop := LN.HomExtSt
def logOm (E : Type) [Field E] [NumberField E] {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) : ℂ :=
  (Real.eulerMascheroniConstant + Real.log (2 * Real.pi / NumberField.rootDiscr E) : ℝ) -
    deriv χ.LFunction 1 / χ.LFunction 1
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
def EllMap {R R' : Type} [CommRing R] [CommRing R'] {ω : R} {ω' : R'} (C' : Ell H R' ω') (C : Ell H R ω)
    (f : R →+* R') (φ : C'.P.A.left ⟶ C.P.A.left) : Prop :=
  f ω = ω' ∧ IsPolFibre f C.P C'.P φ ∧ IsVecOver f φ C.v C'.v ∧
    ∀ a, (C'.act.act a).left ≫ φ = φ ≫ (C.act.act a).left
def Ell.IsPrincipalAt {R : Type} [CommRing R] {ω : R} (C : Ell H R ω) (σ : R →+* ℂ) : Prop :=
  ∀ (Q : Out.PolAV (Sp ℂ)) (φ : Q.A.left ⟶ C.P.A.left), IsPolFibre σ C.P Q φ → ∀ u : HolUnif Q.A Q.L Q.g,
    ∃ c : ℂ, c ≠ 0 ∧ PureType.IsQuadLattice u.Λ H.d c
def Ell.HasPeriod {M : Type} [Field M] [NumberField M] {ω : 𝓞 M} (C : Ell H (𝓞 M) ω) (x : ℝ) : Prop :=
  ∃ n : (M →+* ℂ) → ℝ, (∀ s, 0 < n s ∧ ∀ r, IsLieNormSq C.P C.v (s.comp (algebraMap (𝓞 M) M)) r ↔ r = n s) ∧
    -meanLog M n = x
def IsFam {R : Type} [CommRing R] {ω : R} (C : Ell H R ω) (T : PAT H (Sp R)) {D : Datum H}
    (h : D.La → D.La → OK H) (L : Submodule (𝓞 E) D.La) (φ : L → (C.P.A ⟶ T.t.G)) : Prop :=
  (∀ a, Serre.IsLinearHom C.act (Serre.comapAct T.t.act (algebraMap (OK H) (𝓞 E))) (φ a)) ∧
    (∀ a b, φ (a + b) = φ a * φ b) ∧ (∀ (s : 𝓞 E) a, φ (s • a) = φ a ≫ T.t.act.act s) ∧
    ∀ a b : L, LamEq T.t.PP.L (φ a) (φ b) C.P.L (C.act.act (h a b)) (𝟙 C.P.A)
def OntoAt {S : Scheme.{0}} {I : Type} {B : I → Over S} {A : Over S} [GrpObj A] (φ : ∀ i, B i ⟶ A) {k : Type} [Field k]
    (t : Sp k ⟶ S) : Prop :=
  ∀ y : Over.mk t ⟶ A, ∃ (n : ℕ) (i : Fin n → I) (x : ∀ m, Over.mk t ⟶ B (i m)),
    y = (List.ofFn fun m => x m ≫ φ (i m)).prod
def IsExp {R : Type} [CommRing R] (T : PAT H (Sp R)) (σ : R →+* ℂ) (D : Datum H) {g : ℕ} (ty : Fin g → (E →+* ℂ))
    (Pe : D.La →+ (Fin g → ℂ)) (e : (Fin g → ℂ) → (Over.mk (spMap σ) ⟶ T.t.G)) : Prop :=
  IsPeriod D ty Pe ∧ IsHolTo Set.univ (fun z => (e z).left) ∧ (∀ z w, e (z + w) = e z * e w) ∧ Function.Surjective e ∧
    (∀ z, e z = 1 ↔ z ∈ Pe.range) ∧ (∀ (a : 𝓞 E) z, e (fun k => ty k (a : E) * z k) = e z ≫ T.t.act.act a) ∧
    ∀ (k : ℕ) (a b : D.La) (c : ℂˣ), 0 < k → (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (D.EF a b : ℂ) / k) →
      Out.WeilIs T.t.G T.t.PP.L k (e ((k : ℂ)⁻¹ • Pe a)) (e ((k : ℂ)⁻¹ • Pe b)) (unitOn c)
structure CMLat {D : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {Pe : D.La →+ (Fin g → ℂ)} (hP : IsPeriod D ty Pe)
    (p q : ℕ) where
  D₁ : Bool → Datum H
  sigP : (D₁ true).p = 1 ∧ (D₁ true).q = 0
  sigM : (D₁ false).p = 0 ∧ (D₁ false).q = 1
  f : ∀ j : Fin p ⊕ Fin q, (D₁ j.isLeft).La →ₗ[𝓞 E] D.La
  pure : ∀ (j : Fin p ⊕ Fin q) a, f j a ∈ PureType.lat hP (if j.isLeft then H.rt0 else -H.rt0)
  hh : Fin p ⊕ Fin q → 𝓞 E
  form : ∀ j a b, D.EF (f j a) (f j b) = (D₁ j.isLeft).EF (hh j • a) b
  span : ∃ n : ℕ, 0 < n ∧ ∀ a : D.La, ∃ x : ∀ j : Fin p ⊕ Fin q, (D₁ j.isLeft).La, n • a = ∑ j, f j (x j)
variable {K : Type} [Field K] [NumberField K]
def GenFib.key {P : Out.PolAV (Sp (𝓞 K))} (F : GenFib P) (hg : 1 ≤ F.P₀.g) (rig : LB.Gen (F.P₀.L.pull (eSec F.P₀.A)))
    (hr : rig.IsGen) (th : F.P₀.L.Sec)
    (hth : ∀ s : Sp K, ∃ x : F.P₀.A.left, F.P₀.A.hom x = s ∧ x ∈ Out.nonzeroLocus th) : KeyIn K :=
  ⟨F.P₀, hg, rig, hr, th, hth, F.v, F.basis⟩
def IsThetaDeg (x : KeyIn K) (δ : ℝ) : Prop :=
  ∃ (oa : HeightOneSpectrum (𝓞 K) → ℤ) (nth : (K →+* ℂ) → ℝ),
    (∀ 𝔭, ∃ (a : K) (M : Matrix (Fin x.P.g) (Fin x.P.g) K), KeyPow.IsLocalModel x 𝔭 a M ∧
      𝔭.valuation K a = WithZero.exp (-oa 𝔭)) ∧
    (∀ σ : K →+* ℂ, ∃ (x' : KeyIn ℂ) (nη : ℝ), KeyPB x' x σ ∧ KeyPow.IsArchNorm x' (nth σ) nη) ∧
    (Function.support oa).Finite ∧
    δ = (∑ᶠ 𝔭, (oa 𝔭 : ℝ) * Real.log (Ideal.absNorm 𝔭.asIdeal) + (1 / 2) * ∑ σ, Real.log (nth σ)) / Module.finrank ℚ K
example {S : Scheme.{0}} {A : Over S} [GrpObj A] {k : Type} [Field k] (t : Sp k ⟶ S) :
    OntoAt (B := fun _ : Unit => A) (fun _ => 𝟙 A) t :=
  fun y => ⟨1, fun _ => (), fun _ => y, by simp⟩
example {S : Scheme.{0}} {A : Over S} [GrpObj A] {k : Type} [Field k] (t : Sp k ⟶ S) {B : Empty → Over S}
    (φ : ∀ i, B i ⟶ A) : OntoAt φ t ↔ ∀ y : Over.mk t ⟶ A, y = 1 := by
  refine forall_congr' fun y => ⟨?_, fun h => ⟨0, Fin.elim0, fun m => m.elim0, by simpa using h⟩⟩
  rintro ⟨_ | n, i, x, h⟩
  · simpa using h
  · exact (i 0).elim
namespace CMLat
variable {D : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {Pe : D.La →+ (Fin g → ℂ)} {hP : IsPeriod D ty Pe} {p q : ℕ}
def ofPositive (hp : D.p = 1) (hq : D.q = 0) (hP : IsPeriod D ty Pe) (hty : IsTypeFn H 1 0 ty) : CMLat hP 1 0 where
  D₁ b := match b with
    | true => D
    | false => oppDatum D
  sigP := ⟨hp, hq⟩
  sigM := ⟨hq, hp⟩
  f j := match j with
    | .inl _ => LinearMap.id
    | .inr k => k.elim0
  pure j a := match j, a with
    | .inl _, a => by simp [PureType.lat_eq_top hP hty]
    | .inr k, _ => k.elim0
  hh _ := 1
  form j a b := match j, a, b with
    | .inl _, a, b => by rw [one_smul]; rfl
    | .inr k, _, _ => k.elim0
  span := ⟨1, one_pos, fun a => ⟨fun j => match j with
    | .inl _ => a
    | .inr k => k.elim0, by simp; rfl⟩⟩
def ofNegative (hp : D.p = 0) (hq : D.q = 1) (hP : IsPeriod D ty Pe) (hty : IsTypeFn H 0 1 ty) : CMLat hP 0 1 where
  D₁ b := match b with
    | true => oppDatum D
    | false => D
  sigP := ⟨hq, hp⟩
  sigM := ⟨hp, hq⟩
  f j := match j with
    | .inl k => k.elim0
    | .inr _ => LinearMap.id
  pure j a := match j, a with
    | .inl k, _ => k.elim0
    | .inr _, a => fun j hj => by
      exfalso
      have h2 : ty j (H.rt : E) ^ 2 = H.rt0 ^ 2 := by
        rw [← map_pow, HostModel.coe_sq_eq_neg H.rt_sq, H.sqrt_neg_disc_sq, map_neg, map_natCast]
      have h3 := (sq_eq_sq_iff_eq_or_eq_neg.1 h2).resolve_right (by simpa using hj)
      have : Nonempty {i // ty i = ty j} := ⟨⟨j, rfl⟩⟩
      exact absurd ((hty (ty j)).1 h3) Nat.card_pos.ne'
  hh _ := 1
  form j a b := match j, a, b with
    | .inl k, _, _ => k.elim0
    | .inr _, a, b => by rw [one_smul]; rfl
  span := ⟨1, one_pos, fun a => ⟨fun j => match j with
    | .inl k => k.elim0
    | .inr _ => a, by simp; rfl⟩⟩
end CMLat
end GlobalTheory.CM
end


