-- Prove2me | solution 1 for GlobalTheory.UnifPoint.point_eq_iff_isometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:08:31.031609+00:00
-- url     : https://prove2.me/submissions/0f4cf12a-0d48-4e40-8714-6fb0d1e35f63

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_67.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqIffIsometry
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_17.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PointEqIffIsometry
import Theorems.hex_37.hex_78.Thm_GlobalTheory_UnifPoint_exists_fibre_unif
import Theorems.hex_b2.hex_1b.Thm_GlobalTheory_UnifPoint_div_eq_iff
import Theorems.hex_73.hex_6f.Thm_GlobalTheory_UnifPoint_exists_isometry
import Theorems.hex_ad.hex_23.Thm_GlobalTheory_UnifPoint_exists_objMap
import Theorems.hex_15.hex_95.Thm_GlobalTheory_UnifPoint_exists_pointEquiv
import Theorems.hex_c4.hex_63.Thm_GlobalTheory_UnifPoint_exists_sabMap
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk


section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
namespace GlobalTheory.UnifPoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S : Scheme.{0}} {g : ℕ}
private theorem eq_of_left_comp_sabMap_phi_eq {S : Scheme.{0}} {t₁ : SAB H (Sp ℂ)} {t : SAB H S} {y : Sp ℂ ⟶ S}
    (m : SABMap t₁ t y) {x x' : 𝟙_ (Over (Sp ℂ)) ⟶ t₁.G} (h : x.left ≫ m.φ = x'.left ≫ m.φ) : x = x' := by
  obtain ⟨β, hβ⟩ := exists_pointEquiv m.cart
  apply β.injective
  apply Over.OverMorphism.ext
  rw [hβ, hβ]
  exact h
private theorem comp_left_eq_toUnit_comp_left {X : Scheme.{0}} (y : Sp ℂ ⟶ X) {G : Over X} (s : 𝟙_ (Over X) ⟶ G) :
    y ≫ s.left = (toUnit (Over.mk y) ≫ s).left := by
  rw [Over.comp_left]
  congr 1
end GlobalTheory.UnifPoint
end
end

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.UnifPoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S : Scheme.{0}} {g : ℕ}
namespace GlobalTheory.UnifPoint
theorem _root_.solution : ThetaUnifAV → Out.Laws → (∀ (P P' : Out.PolAV (Sp ℂ)) (g : ℕ) (u
    : HolUnif P.A P.L g) (u' : HolUnif P'.A P'.L g) (F : (Fin g → ℂ) →ₗ[ℂ] (Fin g →
    ℂ)), P.g = g → P'.g = g → (∀ z ∈ u.Λ, F z ∈ u'.Λ) → ∃ f : P.A ⟶ P'.A, IsMonHom f ∧ ∀ z, u'.ex (F
    z) = u.ex z ≫ f) → (∀ (k : Type) [Field k] [IsAlgClosed k] (P P' : Out.PolAV (Sp k)) (α
    : P.A ⟶ P'.A) (p d : ℕ), IsMonHom α → p.Prime → CharZero k → (∀ (n : ℕ) (x y : 𝟙_ (Over (Sp
    k)) ⟶ P.A) (c
    : kˣ), 0 < n → n.Coprime p → x ^ n = 1 → y ^ n = 1 → Out.WeilIs P.A P.L n x y (unitOn
    c) → Out.WeilIs P'.A P'.L n (x ≫ α) (y ≫ α) (unitOn (c ^ d))) → LBIso (abelian₂ P.A (lbPow P.L
    d)) (abelian₂ P.A (P'.L.pull α.left))) → (∀ (E : Type) [Field E] [NumberField E] [IsCMField
    E] (H : Host E) (D : Datum H) (l : Level H) (B B' : Type) [CommRing B] [CommRing B'] (b
    : Base l B) (b' : Base l B') (j : B →+* B') (S S' : Scheme.{0}) (s : S ⟶ Sp B) (s'
    : S' ⟶ Sp B') (f
    : S' ⟶ S), j b.ρ = b'.ρ → j b.ζ = b'.ζ → f ≫ s = s' ≫ spMap j → ∀ o : Obj D l b s, ∃ o' : Obj D l b' s', Nonempty (ObjMap
    o' o f)) → (∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l
    : Level H) (B B' B'' : Type) [CommRing B] [CommRing B'] [CommRing B''] (b : Base l B) (b'
    : Base l B') (b'' : Base l B'') (S S' S'' : Scheme.{0}) (s : S ⟶ Sp B) (s' : S' ⟶ Sp B') (s''
    : S'' ⟶ Sp B'') (o : Obj D l b s) (o' : Obj D l b' s') (o''
    : Obj D l b'' s''), (∃ m : ObjMap o o (𝟙 S), m.toSABMap.φ = 𝟙 _) ∧ ∀ (f : S' ⟶ S) (f'
    : S'' ⟶ S') (m : ObjMap o' o f), (∀ m' : ObjMap o'' o' f', ∃ m'' : ObjMap o'' o (f' ≫
    f), m''.toSABMap.φ = m'.toSABMap.φ ≫ m.toSABMap.φ) ∧ (∀ m'' : ObjMap o'' o (f' ≫
    f), ∃ m' : ObjMap o'' o' f', m''.toSABMap.φ = m'.toSABMap.φ ≫ m.toSABMap.φ)) → (∀ (E
    : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (B
    : Type) [CommRing B] (b : Base l B) (S : Scheme.{0}) (s : S ⟶ Sp B) (o
    : Obj D l b s), IsAbelianScheme o.t.G ∧ SmoothOfRelativeDimension (Module.finrank ℚ E / 2 * (D.p
    + D.q)) o.t.G.hom ∧ Out.Rigidified o.t.G o.t.PP.L ∧ Out.Sym o.t.G o.t.PP.L) → (∀ (E
    : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo
    : Moduli D l) (B : Type) [CommRing B] (b : Base l B) (j : KA l →+* B) (S : Scheme.{0}) (s
    : S ⟶ Sp B) (o : Obj D l b s), IsReduced S → j (baseKA l).ρ = b.ρ → j (baseKA
    l).ζ = b.ζ → ∃! f : S ⟶ Xo.X, f ≫ Xo.s = s ≫ spMap j ∧ Nonempty (ObjMap o Xo.univ f)) → ∀ (E
    : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo
    : Moduli D l) (σ : KA l →+* ℂ) (g : ℕ) (ty : Fin g → (E →+* ℂ)), 1 ≤ D.p + D.q → σ (baseKA
    l).ρ = H.rt0 → IsTypeFn H D.p D.q ty → ∀ (D' D'' : Datum H) (t : D.La →ₗ[𝓞 E] D'.La) (t'
    : D.La →ₗ[𝓞 E] D''.La) (P : D'.La →+ (Fin g → ℂ)) (P' : D''.La →+ (Fin g → ℂ)) (y y'
    : Sp ℂ ⟶ Xo.X) (e : (Fin g → ℂ) → (Over.mk y ⟶ Xo.univ.t.G)) (e' : (Fin g → ℂ) → (Over.mk y' ⟶
    Xo.univ.t.G)), (y ≫ Xo.s = spMap σ ∧ IsPeriod D' ty P ∧ ((∀ z w, e (z + w) = e z * e w) ∧
    Function.Surjective e ∧ IsHolTo Set.univ (fun z => (e z).left) ∧
    (∀ w, ∃! v : epsPt y ⟶ Xo.univ.t.G, IsDerivAt0 (fun z => (e z).left) w v.left) ∧
    (∀ v : epsPt y ⟶ Xo.univ.t.G, spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫ v.left = (e
    0).left → ∃! w, IsDerivAt0 (fun z => (e z).left) w v.left)) ∧ (∀ z, e z = 1 ↔ z ∈ (P).range) ∧
    (∀ (a : 𝓞 E) z, e (fun k => ty k (a : E) * z k) = e z ≫ Xo.univ.t.act.act a) ∧ (∀ (k : ℕ) (a a₂
    : D'.La) (c : ℂˣ), 0 < k → (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (D'.EF a a₂ : ℂ)
    / k) → Out.WeilIs Xo.univ.t.G Xo.univ.t.PP.L k (e ((k : ℂ)⁻¹ • P a)) (e ((k : ℂ)⁻¹ • P
    a₂)) (unitOn c)) ∧ (∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞
    E) D.La), toUnit _ ≫ Xo.univ.eta a = e ((l.M : ℂ)⁻¹ • P (t a))) ∧
    ∀ a, toUnit _ ≫ Xo.univ.etaA a = e ((l.A : ℂ)⁻¹ • P (t a))) → (y' ≫ Xo.s = spMap σ ∧ IsPeriod
    D'' ty P' ∧ ((∀ z w, e' (z + w) = e' z * e' w) ∧ Function.Surjective e' ∧ IsHolTo Set.univ
    (fun z => (e' z).left) ∧ (∀ w, ∃! v : epsPt y' ⟶ Xo.univ.t.G, IsDerivAt0 (fun z => (e'
    z).left) w v.left) ∧ (∀ v : epsPt y' ⟶ Xo.univ.t.G, spMap (TrivSqZeroExt.fstHom ℂ ℂ
    ℂ).toRingHom ≫ v.left = (e' 0).left → ∃! w, IsDerivAt0 (fun z => (e' z).left) w v.left)) ∧
    (∀ z, e' z = 1 ↔ z ∈ (P').range) ∧ (∀ (a : 𝓞 E) z, e' (fun k => ty k (a
    : E) * z k) = e' z ≫ Xo.univ.t.act.act a) ∧ (∀ (k : ℕ) (a a₂ : D''.La) (c : ℂˣ), 0 < k → (c
    : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (D''.EF a a₂ : ℂ) /
    k) → Out.WeilIs Xo.univ.t.G Xo.univ.t.PP.L k (e' ((k : ℂ)⁻¹ • P' a)) (e' ((k : ℂ)⁻¹ • P'
    a₂)) (unitOn c)) ∧ (∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞
    E) D.La), toUnit _ ≫ Xo.univ.eta a = e' ((l.M : ℂ)⁻¹ • P' (t' a))) ∧
    ∀ a, toUnit _ ≫ Xo.univ.etaA a = e' ((l.A : ℂ)⁻¹ • P' (t' a))) → (y = y' ↔ ∃ (gam : D'.La ≃ₗ[𝓞
    E] D''.La) (h : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)), (∀ a b, D''.EF (gam a) (gam
    b) = D'.EF a b) ∧ (∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞
    E) D.La), ∃ x, gam (t a) = t' a + l.M • x) ∧ (∀ a, ∃ x, gam (t
    a) = t' a + l.A • x) ∧ ∀ a, P' (gam a) = h (P a)) := by
  intro hT hLaws hA hW hBC hComp hAb hMod E _ _ _ H D l Xo σ g ty hpq hρ hty D' D'' t t' P P' y y' e e' hy hy'
  obtain ⟨hys, hP, hexp, hker, hact, hweil, heta, hetaA⟩ := hy
  obtain ⟨hys', hP', hexp', hker', hact', hweil', heta', hetaA'⟩ := hy'
  have hx : IsExp e := hexp
  have hx' : IsExp e' := hexp'
  have hr : ReadsPeriods Xo.univ.t unitOn D' ty P e := ⟨hker, hact, hweil⟩
  have hr' : ReadsPeriods Xo.univ.t unitOn D'' ty P' e' := ⟨hker', hact', hweil'⟩
  have hM : 0 < l.M := by
    have := l.three_le
    omega
  constructor
  · rintro rfl
    obtain ⟨gam, h, hEF, hPh, heh⟩ := exists_isometry hP hP' hx hx' hr hr'
    refine ⟨gam, h, hEF, fun a ha => ?_, fun a => ?_, hPh⟩
    · rw [← div_eq_iff hP'.2.1 hx'.1 hker' hM, ← heta' a ha, heta a ha, ← heh, map_smul, hPh]
    · rw [← div_eq_iff hP'.2.1 hx'.1 hker' l.A_pos, ← hetaA' a, hetaA a, ← heh, map_smul, hPh]
  · rintro ⟨gam, h, hEF, hMl, hAl, hPh⟩
    let b : Base l ℂ := baseOfEmb σ
    obtain ⟨o₁, ⟨m₁⟩⟩ := hBC E H D l (KA l) ℂ (baseKA l) b σ Xo.X (Sp ℂ) Xo.s (𝟙 _) y rfl rfl
      (by simp [hys]) Xo.univ
    obtain ⟨o₂, ⟨m₂⟩⟩ := hBC E H D l (KA l) ℂ (baseKA l) b σ Xo.X (Sp ℂ) Xo.s (𝟙 _) y' rfl rfl
      (by simp [hys']) Xo.univ
    obtain ⟨e₁, he₁, ha₁, hs₁, hr₁, hu₁⟩ := exists_fibre_unif m₁.toSABMap hP hx hr
    obtain ⟨e₂, he₂, ha₂, hs₂, hr₂, hu₂⟩ := exists_fibre_unif m₂.toSABMap hP' hx' hr'
    have p₁ := hAb E H D l ℂ b (Sp ℂ) (𝟙 _) o₁
    have p₂ := hAb E H D l ℂ b (Sp ℂ) (𝟙 _) o₂
    obtain ⟨m, hm⟩ := exists_sabMap hT hLaws.globalFns hA hW o₁ o₂ p₁ p₂ hP hP' ha₁ hs₁ hs₂ hr₁ hr₂ hu₁ hu₂
      gam h hEF hPh
    have shift : ∀ (n : ℕ), 0 < n → ∀ (a : D.La) (x : D''.La), gam (t a) = t' a + n • x →
        e₂ (h ((n : ℂ)⁻¹ • P (t a))) = e₂ ((n : ℂ)⁻¹ • P' (t' a)) := by
      intro n hn a x hgx
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      have h1 : e₂ ((n : ℂ)⁻¹ • P' (n • x)) = 1 := by
        rw [hr₂.1, AddMonoidHom.mem_range]
        refine ⟨x, ?_⟩
        rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn', one_smul]
      rw [map_smul, ← hPh, hgx, map_add, smul_add, ha₂, h1, _root_.mul_one]
    have eta₁ : ∀ a, o₁.eta a = e₁ ((l.M : ℂ)⁻¹ • P (t a)) ∨
        a ∉ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La) := by
      intro a
      by_cases ha : a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La)
      · left
        refine eq_of_left_comp_sabMap_phi_eq m₁.toSABMap ?_
        exact ((m₁.eta a).trans ((comp_left_eq_toUnit_comp_left y _).trans
          (congrArg Over.Hom.left (heta a ha)))).trans (he₁ _).symm
      · exact Or.inr ha
    have eta₂ : ∀ a, o₂.eta a = e₂ ((l.M : ℂ)⁻¹ • P' (t' a)) ∨
        a ∉ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La) := by
      intro a
      by_cases ha : a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La)
      · left
        refine eq_of_left_comp_sabMap_phi_eq m₂.toSABMap ?_
        exact ((m₂.eta a).trans ((comp_left_eq_toUnit_comp_left y' _).trans
          (congrArg Over.Hom.left (heta' a ha)))).trans (he₂ _).symm
      · exact Or.inr ha
    have etaA₁ : ∀ a, o₁.etaA a = e₁ ((l.A : ℂ)⁻¹ • P (t a)) := fun a =>
      eq_of_left_comp_sabMap_phi_eq m₁.toSABMap (((m₁.etaA a).trans ((comp_left_eq_toUnit_comp_left y _).trans
        (congrArg Over.Hom.left (hetaA a)))).trans (he₁ _).symm)
    have etaA₂ : ∀ a, o₂.etaA a = e₂ ((l.A : ℂ)⁻¹ • P' (t' a)) := fun a =>
      eq_of_left_comp_sabMap_phi_eq m₂.toSABMap (((m₂.etaA a).trans ((comp_left_eq_toUnit_comp_left y' _).trans
        (congrArg Over.Hom.left (hetaA' a)))).trans (he₂ _).symm)
    obtain ⟨mo⟩ := exists_objMap o₁ o₂ m
      (fun a ha => by
        obtain ⟨x, hgx⟩ := hMl a ha
        rw [(eta₁ a).resolve_right (not_not_intro ha), (eta₂ a).resolve_right (not_not_intro ha), hm,
          shift l.M hM a x hgx])
      (fun a => by
        obtain ⟨x, hgx⟩ := hAl a
        rw [etaA₁ a, etaA₂ a, hm, shift l.A l.A_pos a x hgx])
    obtain ⟨m₃, -⟩ := ((hComp E H D l (KA l) ℂ ℂ (baseKA l) b b Xo.X (Sp ℂ) (Sp ℂ) Xo.s (𝟙 _) (𝟙 _)
      Xo.univ o₂ o₁).2 y' (𝟙 _) m₂).1 mo
    obtain ⟨f₀, -, huniq⟩ := hMod E H D l Xo ℂ b σ (Sp ℂ) (𝟙 _) o₁ inferInstance rfl rfl
    have k₁ := huniq y ⟨by simp [hys], ⟨m₁⟩⟩
    have k₂ := huniq (𝟙 _ ≫ y') ⟨by simp [hys'], ⟨m₃⟩⟩
    rw [Category.id_comp] at k₂
    exact k₁.trans k₂.symm
end GlobalTheory.UnifPoint
