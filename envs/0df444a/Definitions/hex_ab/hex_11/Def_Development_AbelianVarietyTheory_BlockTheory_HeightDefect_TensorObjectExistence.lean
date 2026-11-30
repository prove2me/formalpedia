-- Prove2me | Definitions.hex_ab.hex_11.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_TensorObjectExistence
-- name    : Development_AbelianVarietyTheory_BlockTheory_HeightDefect_TensorObjectExistence
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:00:27.894733+00:00
-- url     : https://prove2.me/theorems/ab11ac3d-7e7a-51db-8cf5-b5a3208a7d83
-- title:
--   Tensor Object Existence
-- statement:
--   Definitions and structural lemmas for Tensor Object Existence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/TensorObjectExistence.lean

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CM
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.TensorObjectExistence
def TensorExists : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (M : Type) [Field M] [NumberField M] (ω : 𝓞 M)
    (C : Ell H (𝓞 M) ω) (D : Datum H) (ε : ℤˣ) (h : D.La → D.La → OK H), IsKForm D ε h →
    (∀ x : D.La, x ≠ 0 → 0 < (ε : ℤ) * D.EF (H.w0 • x) x) →
    ∃ T : PAT H (Sp (𝓞 M)), Nonempty (IsTen C D h T)
def TensorIsObject : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (M : Type) [Field M] [NumberField M] (ω : 𝓞 M)
    (C : Ell H (𝓞 M) ω) (D : Datum H) (ε : ℤˣ) (h : D.La → D.La → OK H) (T : PAT H (Sp (𝓞 M))), IsKForm D ε h →
    Nonempty (IsTen C D h T) →
    ∀ (l : Level H) (K' : Type) [Field K'] [NumberField K'] (β : 𝓞 M →+* K') (κ : KA l →+* K'),
      (D.q = 0 ∧ κ (baseKA l).ρ = β (2 * ω - 1)) ∨ (D.p = 0 ∧ κ (baseKA l).ρ = -β (2 * ω - 1)) →
      ∃ (K₁ : Type) (_ : Field K₁) (_ : NumberField K₁) (j : K' →+* K₁)
        (o : Obj D l (baseKA l) (spMap (j.comp κ))), Nonempty (SABMap o.t T.t (spMap (j.comp β)))
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
def IsExpAt {S : Scheme.{0}} (t : SAB H S) (x : Sp ℂ ⟶ S) (D : Datum H) {g : ℕ} (ty : Fin g → (E →+* ℂ))
    (Pe : D.La →+ (Fin g → ℂ)) (e : (Fin g → ℂ) → (Over.mk x ⟶ t.G)) : Prop :=
  IsPeriod D ty Pe ∧ IsHolTo Set.univ (fun z => (e z).left) ∧ (∀ z w, e (z + w) = e z * e w) ∧ Function.Surjective e ∧
    (∀ z, e z = 1 ↔ z ∈ Pe.range) ∧ (∀ (a : 𝓞 E) z, e (fun k => ty k (a : E) * z k) = e z ≫ t.act.act a) ∧
    ∀ (k : ℕ) (a b : D.La) (c : ℂˣ), 0 < k → (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (D.EF a b : ℂ) / k) →
      Out.WeilIs t.G t.PP.L k (e ((k : ℂ)⁻¹ • Pe a)) (e ((k : ℂ)⁻¹ • Pe b)) (unitOn c)
def TiedToLattices {D : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {Pe : D.La →+ (Fin g → ℂ)} {hP : IsPeriod D ty Pe}
    {p q : ℕ} (Z : CMLat hP p q) {K : Type} [Field K] [NumberField K] {ρ : 𝓞 K} {σ₁ : K →+* ℂ} (X : CMObj H K ρ σ₁ p q)
    (eB : (Fin g → ℂ) → (Over.mk (spMap (σ₁.comp (algebraMap (𝓞 K) K))) ⟶ X.B.t.G)) : Prop :=
  IsExp X.B (σ₁.comp (algebraMap (𝓞 K) K)) D ty Pe eB ∧ X.hh = Z.hh ∧
    ∃ (g₁ : Bool → ℕ) (ty₁ : ∀ b, Fin (g₁ b) → (E →+* ℂ)) (P₁ : ∀ b, (Z.D₁ b).La →+ (Fin (g₁ b) → ℂ))
      (e₁ : ∀ b, (Fin (g₁ b) → ℂ) → (Over.mk (spMap (σ₁.comp (algebraMap (𝓞 K) K))) ⟶ (X.A b).t.G)),
      (∀ b, IsTypeFn H (Z.D₁ b).p (Z.D₁ b).q (ty₁ b) ∧
        IsExp (X.A b) (σ₁.comp (algebraMap (𝓞 K) K)) (Z.D₁ b) (ty₁ b) (P₁ b) (e₁ b)) ∧
      ∀ j : Fin p ⊕ Fin q, ∃ F : (Fin (g₁ j.isLeft) → ℂ) →ₗ[ℂ] (Fin g → ℂ),
        (∀ a, F (P₁ j.isLeft a) = Pe (Z.f j a)) ∧ ∀ z, e₁ j.isLeft z ≫ X.φ j = eB (F z)
def PointCarriesObject : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l)
    (K' : Type) [Field K'] [NumberField K'] (κ : KA l →+* K') (σ' : K' →+* ℂ) (x : Sp ℂ ⟶ Xo.X)
    (D' : Datum H) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (Pe : D'.La →+ (Fin g → ℂ)) (hP : IsPeriod D' ty Pe)
    (e : (Fin g → ℂ) → (Over.mk x ⟶ Xo.univ.t.G)) (Z : CMLat hP D.p D.q),
    1 ≤ D.p + D.q → σ' (κ (baseKA l).ρ) = H.rt0 → x ≫ Xo.s = spMap (σ'.comp κ) → D'.p = D.p → D'.q = D.q → IsTypeFn H D.p D.q ty →
    IsExpAt Xo.univ.t x D' ty Pe e →
    ∃ (K₁ : Type) (_ : Field K₁) (_ : NumberField K₁) (j : K' →+* K₁) (σ₁ : K₁ →+* ℂ) (ρ : 𝓞 K₁)
      (X : CMObj H K₁ ρ σ₁ D.p D.q) (y : Sp K₁ ⟶ Xo.X) (o : Obj D l (baseKA l) (spMap (j.comp κ)))
      (mU : ObjMap o Xo.univ y) (mB : SABMap o.t X.B.t (spMap (algebraMap (𝓞 K₁) K₁)))
      (eB : (Fin g → ℂ) → (Over.mk (spMap (σ₁.comp (algebraMap (𝓞 K₁) K₁))) ⟶ X.B.t.G)),
      σ₁.comp j = σ' ∧ (ρ : K₁) = j (κ (baseKA l).ρ) ∧ y ≫ Xo.s = spMap (j.comp κ) ∧ spMap σ₁ ≫ y = x ∧
      (∀ z, ∃ w : Over.mk (spMap σ₁) ⟶ o.t.G,
        w.left ≫ mU.toSABMap.φ = (e z).left ∧ w.left ≫ mB.φ = (eB z).left) ∧
      TiedToLattices Z X eB
def CMExists : Prop := (TensorExists ∧ TensorIsObject) ∧ PointCarriesObject
example (D : Datum H) (ε : ℤˣ) : ∃ h : D.La → D.La → OK H, IsKForm D ε h :=
  ⟨fun x y => (((ε : ℤ) * (D.EF (H.w0 • x) y - D.EF x y) : ℤ) : OK H) + (((ε : ℤ) * D.EF x y : ℤ) : OK H) * wK H,
    fun x y => by simp [wK]⟩
end GlobalTheory.IndefiniteRowSideFullHecke.TensorObjectExistence
end


