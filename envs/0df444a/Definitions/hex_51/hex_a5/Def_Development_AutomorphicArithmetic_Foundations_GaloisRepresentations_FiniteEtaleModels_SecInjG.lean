-- Prove2me | Definitions.hex_51.hex_a5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_SecInjG
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_SecInjG
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:36:10.148727+00:00
-- url     : https://prove2.me/theorems/51a59db0-dffd-582b-befb-a8440f857fe7
-- title:
--   Sec Inj G
-- statement:
--   Definitions and structural lemmas for Sec Inj G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/FiniteEtaleModels/SecInjG.lean

import Mathlib
import Definitions.hex_91.hex_09.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_BaseOnto
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_6a.hex_bb.Thm_GlobalTheory_UPel_HT_Hecke_IsHecke_eta
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev GlobalTheory.LKTrip GlobalTheory.LKGeo
open UpperTheory.Gal.Int.Geo
open UpperTheory.Gal.crystallineComparison.Mod (Std TjD KerAt)
open scoped TensorProduct
namespace UpperTheory.Gal.FiniteEtaleModels
section
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {G : HTGroup p} {L : Link D G} {E : Type} [Field E] [NumberField E] {gb : GBase D.toG E}
  {w : HeightOneSpectrum (𝓞 E)} {q : ℕ} [Fact q.Prime] {r : ℤ} {𝔴 𝔫 : Ideal (𝓞 D.F)} {S : Site gb w q r 𝔴 𝔫} {k : ℕ} {T : KS L gb k}
  {N₀ : ℕ} {𝔟₁ 𝔟₂ : Ideal (𝓞 D.F)} {X₁ : Ext S N₀ 𝔟₁} {X₂ : Ext S N₀ 𝔟₂} {𝔴' : Ideal (𝓞 D.F)} {i : ℕ} {h : G.GAf} {M₁ M₂ : Lv p}
  {c₁ c₂ : ℕ} {a₁ a₂ : 𝓞 D.F}
structure BPt (C₁ : X₁.site.Cl (T.M M₁).univ c₁ a₁) (C₂ : X₂.site.Cl (T.M M₂).univ c₂ a₂) (W : Wit T h M₁ M₂)
    {f : X₁.Y.X ⟶ X₂.M.X} (mf : ObjMap X₁.Y.univ X₂.M.univ f) {c : ℕ} (Tj : TjD X₂.M r 𝔴' i c) : Type where
  y : (T.M M₁).X ⟶ Tj.Y
  ys : y ≫ Tj.s = C₁.j ≫ f
  yt : y ≫ Tj.t = W.π ≫ C₂.j ≫ X₂.π
  fa : (T.M M₁).univ.A.left ⟶ Tj.o.A.left
  fb : W.o.A.left ⟶ Tj.o'.A.left
  ca : IsGrpPullback (T.M M₁).univ.A Tj.o.A y fa
  cb : IsGrpPullback W.o.A Tj.o'.A y fb
  sq : fa ≫ Tj.ψ.left = W.ψ.left ≫ fb
  ms : fa ≫ Tj.ms.φ = C₁.m.φ ≫ mf.φ
  mt : fb ≫ Tj.mt.φ = W.φ.φ ≫ C₂.m.φ ≫ X₂.mπ.φ
end
def IsogG : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R' : Type) [CommRing R'] [Algebra ℚ R'] (gb : GBase D.toG R')
    (q : ℕ) [Fact q.Prime] (r : ℤ) (𝔴₀ 𝔴 : Ideal (𝓞 D.F)) (atq : AtPrime D q r 𝔴₀) (sp : _), D.m = 1 → 𝔴.IsMaximal → uId D q r ≤ 𝔴 →
    ∀ (R : Type) [CommRing R] (b : Base (datAt atq sp) R) (N₀ : ℕ), N₀.Coprime q → ∀ (i e : ℕ), Ideal.absNorm 𝔴 ^ i = q ^ e →
    ∀ (h u : G.GAf), IsTjElt L q r 𝔴 i h → Integ L h → u ∈ L.KN N₀ → ∀ (N' N : Lv p) (c' c : ℕ), N'.1 = N₀ * c' → N.1 = N₀ * c →
    ∀ (X : Scheme.{0}) (s : X ⟶ Sp R') (o' : GObj gb N'.1 s) (o : GObj gb N.1 s) (ψ : o'.A ⟶ o.A), IsTrans L (h * u) o' o ψ →
    ∀ (s₀ : X ⟶ Sp R) (o₁ o₂ : Obj b N₀ s₀) (n₁ : QMap (D := datAt atq sp) (gb := gb) o' o₁ (𝟙 _) c')
      (n₂ : QMap (D := datAt atq sp) (gb := gb) o o₂ (𝟙 _) c),
    ∃ ψ₀ : o₁.A ⟶ o₂.A, n₁.φ ≫ ψ₀.left = ψ.left ≫ n₂.φ ∧ ES.IsPIsog (q ^ e) o₁ o₂ ψ₀ ∧ ES.IsTj (D := datAt atq sp) r 𝔴 i o₁ o₂ ψ₀
def TjExG : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R] (b : Base D R) (N : ℕ),
    3 ≤ N → N.Coprime p → (p : R) ∈ IsLocalRing.maximalIdeal R → D.m = 1 → ∀ (r : ℤ) (w : Ideal (𝓞 D.F)) (j e : ℕ), w.IsMaximal →
    ES.uIdeal D r ≤ w → j ≤ D.n → (0 < j → 0 < e) → ∀ M : Model b N, Nonempty (TjD M r w j (p ^ e))
def SecInjG : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (N : ℕ), 3 ≤ N → N.Coprime p → D.m = 1 →
    ∀ (r : ℤ) (w : Ideal (𝓞 D.F)) (j e : ℕ), w.IsMaximal → ES.uIdeal D r ≤ w → j ≤ D.n → (0 < j → 0 < e) →
    ∀ (M : Model b N) (T : TjD M r w j (p ^ e)) (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
      (x : Sp K ⟶ M.X) (y y' : Sp K ⟶ T.Y), y ≫ T.s = x → y' ≫ T.s = x →
    (∀ g : Over.mk x ⟶ M.univ.A, ES.KilledBy M.univ w g → (KerAt T y g.left ↔ KerAt T y' g.left)) → y = y'
def DescExt : Prop :=
  ∀ (O E : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E] [IsFractionRing O E]
    (V X Y B : Scheme.{0}) (s : X ⟶ Sp O) (σ : V ⟶ Sp E) (j : V ⟶ X) (ov : j ≫ s = σ ≫ spMap (algebraMap O E)), Smooth s →
    IsFinite (pullback.lift j σ ov) → Etale (pullback.lift j σ ov) →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ X) (τ : Sp Ω ⟶ Sp E), x ≫ s = τ ≫ spMap (algebraMap O E) → ∃ v, v ≫ j = x ∧ v ≫ σ = τ) →
    ∀ (f : X ⟶ B) (g : Y ⟶ B) (y : V ⟶ Y), IsFinite g → y ≫ g = j ≫ f →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x x' : Sp Ω ⟶ V), x ≫ j = x' ≫ j → x ≫ y = x' ≫ y) → ∃ y' : X ⟶ Y, j ≫ y' = y ∧ y' ≫ g = f
def LatB : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (q : ℕ) (r : ℤ) (𝔴 𝔟₁ 𝔟₂ : Ideal (𝓞 D.F)) (i : ℕ) (h : G.GAf),
    AtPrime D q r 𝔴 → IsTjElt L q r 𝔴 i h → Integ L h → 𝔟₁ ≤ 𝔟₂ * 𝔴 → (∃ e : ℕ, uId D q r ^ e ≤ 𝔟₁) →
    ∀ (M₁ M₂ : Lv p) (a₁ a₂ : 𝓞 D.F), IsGen a₁ M₁.1 𝔟₁ → IsGen a₂ M₂.1 𝔟₂ → ∀ y : D.La, ∃ x : D.La, ∃ v ∈ LaHat D,
      L.actG h (inAf D (M₂.1 • algebraMap (𝓞 D.F) D.O a₁ • x)) = inAf D (M₁.1 • algebraMap (𝓞 D.F) D.O a₂ • y) + (M₁.1 * M₂.1) • v
def EtaPtB : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R] (gb : GBase D.toG R)
    (h : G.GAf) (X : Scheme.{0}) (s : X ⟶ Sp R) (N' N : Lv p) (o' : GObj gb N'.1 s) (o : GObj gb N.1 s) (ψ : o'.A ⟶ o.A), IsTrans L h o' o ψ →
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (z : Sp Ω ⟶ X) (x y : D.La),
    (∃ v ∈ LaHat D, L.actG h (inAf D (N.1 • x)) = inAf D (N'.1 • y) + (N'.1 * N.1) • v) →
    toUnit (Over.mk z) ≫ o'.eta x ≫ ψ = toUnit (Over.mk z) ≫ o.eta y
def BRead : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G), Sc D G → ∀ (E : Type) [Field E] [NumberField E] (gb : GBase D.toG E)
    (w : HeightOneSpectrum (𝓞 E)) (q : ℕ) [Fact q.Prime] (r : ℤ) (𝔴 𝔫 : Ideal (𝓞 D.F)) (S : Site gb w q r 𝔴 𝔫) (k : ℕ) (T : KS L gb k)
    (N₀ : ℕ) (𝔟₁ 𝔟₂ : Ideal (𝓞 D.F)) (X₁ : Ext S N₀ 𝔟₁) (X₂ : Ext S N₀ 𝔟₂) (𝔴' : Ideal (𝓞 D.F)) (i : ℕ), 𝔴'.IsMaximal → uId D q r ≤ 𝔴' →
    𝔟₁ ≤ 𝔟₂ * 𝔴' → i ≤ D.n → ∀ (h : G.GAf), Integ L h → IsTjElt L q r 𝔴' i h → ∀ (M₁ M₂ : Lv p) (c₁ c₂ : ℕ) (a₁ a₂ : 𝓞 D.F),
    X₁.site.Num M₁.1 c₁ a₁ → X₂.site.Num M₂.1 c₂ a₂ →
    ∀ (C₁ : X₁.site.Cl (T.M M₁).univ c₁ a₁) (C₂ : X₂.site.Cl (T.M M₂).univ c₂ a₂) (W : Wit T h M₁ M₂)
      (f : X₁.Y.X ⟶ X₂.M.X) (mf : ObjMap X₁.Y.univ X₂.M.univ f), f ≫ X₂.M.s = X₁.Y.s →
    ∀ (e : ℕ), Ideal.absNorm 𝔴' ^ i = q ^ e → (0 < i → 0 < e) → ∀ (Tj : TjD X₂.M r 𝔴' i (q ^ e)),
    Nonempty (BPt C₁ C₂ W mf Tj)
def BKer : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G), Sc D G → ∀ (E : Type) [Field E] [NumberField E] (gb : GBase D.toG E)
    (w : HeightOneSpectrum (𝓞 E)) (q : ℕ) [Fact q.Prime] (r : ℤ) (𝔴 𝔫 : Ideal (𝓞 D.F)) (S : Site gb w q r 𝔴 𝔫) (k : ℕ) (T : KS L gb k)
    (N₀ : ℕ) (𝔟₁ 𝔟₂ : Ideal (𝓞 D.F)) (X₁ : Ext S N₀ 𝔟₁) (X₂ : Ext S N₀ 𝔟₂) (𝔴' : Ideal (𝓞 D.F)) (i : ℕ), 𝔴'.IsMaximal → uId D q r ≤ 𝔴' →
    𝔟₁ ≤ 𝔟₂ * 𝔴' → i ≤ D.n → ∀ (h : G.GAf), Integ L h → IsTjElt L q r 𝔴' i h → ∀ (M₁ M₂ : Lv p) (c₁ c₂ : ℕ) (a₁ a₂ : 𝓞 D.F),
    X₁.site.Num M₁.1 c₁ a₁ → X₂.site.Num M₂.1 c₂ a₂ →
    ∀ (C₁ : X₁.site.Cl (T.M M₁).univ c₁ a₁) (C₂ : X₂.site.Cl (T.M M₂).univ c₂ a₂) (W : Wit T h M₁ M₂)
      (f : X₁.Y.X ⟶ X₂.M.X) (mf : ObjMap X₁.Y.univ X₂.M.univ f), f ≫ X₂.M.s = X₁.Y.s →
    ∀ (e : ℕ), Ideal.absNorm 𝔴' ^ i = q ^ e → (0 < i → 0 < e) → ∀ (Tj : TjD X₂.M r 𝔴' i (q ^ e)),
    ∀ (P : BPt C₁ C₂ W mf Tj) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x x' : Sp Ω ⟶ (T.M M₁).X), x ≫ C₁.j = x' ≫ C₁.j → x ≫ P.y = x' ≫ P.y
def BLev : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G), Sc D G → ∀ (E : Type) [Field E] [NumberField E] (gb : GBase D.toG E)
    (w : HeightOneSpectrum (𝓞 E)) (q : ℕ) [Fact q.Prime] (r : ℤ) (𝔴 𝔫 : Ideal (𝓞 D.F)) (S : Site gb w q r 𝔴 𝔫) (k : ℕ) (T : KS L gb k)
    (N₀ : ℕ) (𝔟₁ 𝔟₂ : Ideal (𝓞 D.F)) (X₁ : Ext S N₀ 𝔟₁) (X₂ : Ext S N₀ 𝔟₂) (𝔴' : Ideal (𝓞 D.F)) (i : ℕ), 𝔴'.IsMaximal → uId D q r ≤ 𝔴' →
    𝔟₁ ≤ 𝔟₂ * 𝔴' → i ≤ D.n → ∀ (h : G.GAf), Integ L h → IsTjElt L q r 𝔴' i h → ∀ (M₁ M₂ : Lv p) (c₁ c₂ : ℕ) (a₁ a₂ : 𝓞 D.F),
    X₁.site.Num M₁.1 c₁ a₁ → X₂.site.Num M₂.1 c₂ a₂ →
    ∀ (C₁ : X₁.site.Cl (T.M M₁).univ c₁ a₁) (C₂ : X₂.site.Cl (T.M M₂).univ c₂ a₂) (W : Wit T h M₁ M₂)
      (f : X₁.Y.X ⟶ X₂.M.X) (mf : ObjMap X₁.Y.univ X₂.M.univ f), f ≫ X₂.M.s = X₁.Y.s →
    ∀ (e : ℕ), Ideal.absNorm 𝔴' ^ i = q ^ e → (0 < i → 0 < e) → ∀ (Tj : TjD X₂.M r 𝔴' i (q ^ e)),
    ∀ (P : BPt C₁ C₂ W mf Tj) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x x' : Sp Ω ⟶ (T.M M₁).X), x ≫ C₁.j = x' ≫ C₁.j → x ≫ P.y = x' ≫ P.y →
      x ≫ W.π ≫ C₂.j = x' ≫ W.π ≫ C₂.j
end UpperTheory.Gal.FiniteEtaleModels


