-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.IsoMove.lieModel_isoMove
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:57:29.529686+00:00
-- url     : https://prove2.me/submissions/82eacb2a-a0cf-412b-afb8-aaaaacaf9ff1

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b9.hex_83.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LieModelTransportIsomorphism
import Definitions.hex_24.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsoTransport
import Theorems.hex_c6.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_WeilPull_commIsOf_back
import Theorems.hex_85.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_WeilPull_exists_psi_inv
import Theorems.hex_49.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_WeilPull_exists_theta_back
import Theorems.hex_45.hex_44.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_grp_id
import Theorems.hex_19.hex_de.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_htOm_le
import Theorems.hex_a8.hex_bb.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_lat_le
import Theorems.hex_41.hex_56.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_model
import Theorems.hex_9f.hex_93.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_mv_pow
import Theorems.hex_8e.hex_96.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_mv_push
import Theorems.hex_fa.hex_f1.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_mv_regAt_le
import Theorems.hex_c5.hex_4e.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_mv_stalk
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_52.hex_5f.Thm_ReciprocityTheory_ChartRestriction_G_H1_commIsOf_move
import Theorems.hex_4d.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_theta_move
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.Ar.WeilPull
section Comm
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A] [IsCommMonObj A]
  {f : S' ⟶ S} {φ : A.left ⟶ G.left} (hp : IsGrpPullback A G f φ)
  {T : Over S'} {T₀ : Over S} (τ : T.left ⟶ T₀.left) (hτ : τ ≫ T₀.hom = T.hom ≫ f)
  {L₀ : LB G.left} {L₁ : LB A.left}
theorem comm_clause_iff (hp : IsGrpPullback A G f φ) (τ : T.left ⟶ T₀.left) (hτ : τ ≫ T₀.hom = T.hom ≫ f)
    (σ : T₀.left ⟶ T.left) (h₁ : σ ≫ τ = 𝟙 _) (h₂ : τ ≫ σ = 𝟙 _)
    (hL₀ : L₀.IsLB) (hL₁ : L₁.IsLB) (w : LB.Iso L₁ (L₀.pull φ)) (hw : w.IsGen) (k : ℤ)
    (x y : T ⟶ A) (x₀ y₀ : T₀ ⟶ G) (hx : τ ≫ x₀.left = x.left ≫ φ) (hy : τ ≫ y₀.left = y.left ≫ φ)
    (c₀ : Γ(T₀.left, ⊤)ˣ) (c : Γ(T.left, ⊤)ˣ)
    (hc : ∀ (Z : Scheme.{0}) (r : Z ⟶ T.left) (z : Z), gm (r ≫ τ) z ⊤ c₀ = gm r z ⊤ c) :
    ((∃ θx θy : ThetaGrp A L₁ k T, θx.pt = x ∧ θy.pt = y) ∧
      ∀ θx θy : ThetaGrp A L₁ k T, θx.pt = x → θy.pt = y → CommIsOf A L₁ k θx θy c) ↔
    ((∃ θx θy : ThetaGrp G L₀ k T₀, θx.pt = x₀ ∧ θy.pt = y₀) ∧
      ∀ θx θy : ThetaGrp G L₀ k T₀, θx.pt = x₀ → θy.pt = y₀ → CommIsOf G L₀ k θx θy c₀) := by
  constructor
  · rintro ⟨⟨θx, θy, e₁, e₂⟩, hall⟩
    obtain ⟨ρ, r₁, -⟩ := exists_psi_inv hp τ hτ σ h₁ h₂
    obtain ⟨θx₀, f₁, -⟩ := exists_theta_back hp τ hτ σ h₁ h₂ hL₀ hL₁ w hw k x₀ θx (by rw [e₁]; exact hx)
    obtain ⟨θy₀, f₂, -⟩ := exists_theta_back hp τ hτ σ h₁ h₂ hL₀ hL₁ w hw k y₀ θy (by rw [e₂]; exact hy)
    refine ⟨⟨θx₀, θy₀, f₁, f₂⟩, fun ξ ζ g₁ g₂ => ?_⟩
    obtain ⟨ξ', i₁, m₁⟩ := exists_theta_move hp τ hτ hL₀ hL₁ w hw k x ξ (by rw [g₁]; exact hx)
    obtain ⟨ζ', i₂, m₂⟩ := exists_theta_move hp τ hτ hL₀ hL₁ w hw k y ζ (by rw [g₂]; exact hy)
    exact commIsOf_back hp τ hτ ρ r₁ hL₀ hL₁ w k ξ ζ ξ' ζ' (by rw [i₁, g₁]; exact hx) (by rw [i₂, g₂]; exact hy)
      m₁ m₂ c₀ c hc (hall ξ' ζ' i₁ i₂)
  · rintro ⟨⟨θx₀, θy₀, e₁, e₂⟩, hall⟩
    obtain ⟨θx, f₁, -⟩ := exists_theta_move hp τ hτ hL₀ hL₁ w hw k x θx₀ (by rw [e₁]; exact hx)
    obtain ⟨θy, f₂, -⟩ := exists_theta_move hp τ hτ hL₀ hL₁ w hw k y θy₀ (by rw [e₂]; exact hy)
    refine ⟨⟨θx, θy, f₁, f₂⟩, fun ξ ζ g₁ g₂ => ?_⟩
    obtain ⟨ξ₀, i₁, m₁⟩ := exists_theta_back hp τ hτ σ h₁ h₂ hL₀ hL₁ w hw k x₀ ξ (by rw [g₁]; exact hx)
    obtain ⟨ζ₀, i₂, m₂⟩ := exists_theta_back hp τ hτ σ h₁ h₂ hL₀ hL₁ w hw k y₀ ζ (by rw [g₂]; exact hy)
    exact commIsOf_move hp τ hτ hL₀ hL₁ w k ξ₀ ζ₀ ξ ζ (by rw [i₁, g₁]; exact hx) (by rw [i₂, g₂]; exact hy)
      m₁ m₂ c₀ c hc (hall ξ₀ ζ₀ i₁ i₂)
end Comm
end GlobalTheory.CompanionTheory.Ar.WeilPull
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.Ar.WeilPull
section Comm
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A] [IsCommMonObj A]
  {f : S' ⟶ S} {φ : A.left ⟶ G.left} (hp : IsGrpPullback A G f φ)
  {T : Over S'} {T₀ : Over S} (τ : T.left ⟶ T₀.left) (hτ : τ ≫ T₀.hom = T.hom ≫ f)
  {L₀ : LB G.left} {L₁ : LB A.left}
theorem weilIs_iff_pull (hp : IsGrpPullback A G f φ) (hL₀ : L₀.IsLB) (hL₁ : L₁.IsLB) (w : LB.Iso L₁ (L₀.pull φ))
    (hw : w.IsGen) {X : Scheme.{0}} (g : X ⟶ S') (k : ℤ) (x y : Over.mk g ⟶ A) (x₀ y₀ : Over.mk (g ≫ f) ⟶ G)
    (hx : x.left ≫ φ = x₀.left) (hy : y.left ≫ φ = y₀.left) (c : Γ(X, ⊤)ˣ) :
    WeilIs A L₁ k x y c ↔ WeilIs G L₀ k x₀ y₀ c := by
  have mv : ∀ (V : X.Opens) (q : Over.mk g ⟶ A) (q₀ : Over.mk (g ≫ f) ⟶ G), q.left ≫ φ = q₀.left →
      𝟙 _ ≫ (overResι (T := Over.mk (g ≫ f)) V ≫ q₀).left = (overResι (T := Over.mk g) V ≫ q).left ≫ φ :=
    fun V q q₀ h => by
      rw [Category.id_comp, Over.comp_left, Over.comp_left, Category.assoc, h]; rfl
  have key := fun V : X.Opens => comm_clause_iff (T := overRes (T := Over.mk g) V)
    (T₀ := overRes (T := Over.mk (g ≫ f)) V) hp (𝟙 _)
    (by
      rw [Category.id_comp]
      show V.ι ≫ g ≫ f = (V.ι ≫ g) ≫ f
      rw [Category.assoc]) (𝟙 _) (Category.id_comp _) (Category.id_comp _) hL₀ hL₁ w hw k
    (overResι (T := Over.mk g) V ≫ x) (overResι (T := Over.mk g) V ≫ y)
    (overResι (T := Over.mk (g ≫ f)) V ≫ x₀) (overResι (T := Over.mk (g ≫ f)) V ≫ y₀)
    (mv V x x₀ hx) (mv V y y₀ hy) (unitRes (T := Over.mk (g ≫ f)) V c) (unitRes (T := Over.mk g) V c)
    (fun Z r z => by rw [Category.comp_id]; rfl)
  constructor
  · intro H p
    obtain ⟨V, hV, h⟩ := H p
    exact ⟨V, hV, (key V).1 h⟩
  · intro H p
    obtain ⟨V, hV, h⟩ := H p
    exact ⟨V, hV, (key V).2 h⟩
end Comm
end GlobalTheory.CompanionTheory.Ar.WeilPull
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.Ar.WeilPull
theorem main : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (S S' : Scheme.{0}) (t : SAB H S) (t' : SAB H S') (f : S' ⟶ S) (m : SABMap t' t f) (k : Type) [Field k] (z : Sp k ⟶ S') (a' b' : Over.mk z ⟶ t'.G) (a b : Over.mk (z ≫ f) ⟶ t.G) (n : ℕ) (c : kˣ), a'.left ≫ m.φ = a.left → b'.left ≫ m.φ = b.left → (Out.WeilIs t'.G t'.PP.L n a' b' (unitOn c) ↔ Out.WeilIs t.G t.PP.L n a b (unitOn c)) := by
  intro E _ _ _ H S S' t t' f m k _ z a' b' a b n c ha hb
  obtain ⟨w, hw, -, -⟩ := m.lin
  exact weilIs_iff_pull m.cart t.PP.isLB t'.PP.isLB w hw z n a' b' a b ha hb (unitOn c)
end GlobalTheory.CompanionTheory.Ar.WeilPull
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.weil_pairing_pullback_iff : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (S S' : Scheme.{0}) (t : SAB H S) (t' : SAB H S') (f : S' ⟶ S) (m : SABMap t' t f) (k : Type) [Field k] (z : Sp k ⟶ S') (a' b' : Over.mk z ⟶ t'.G) (a b : Over.mk (z ≫ f) ⟶ t.G) (n : ℕ) (c : kˣ), a'.left ≫ m.φ = a.left → b'.left ≫ m.φ = b.left → (Out.WeilIs t'.G t'.PP.L n a' b' (unitOn c) ↔ Out.WeilIs t.G t.PP.L n a b (unitOn c)) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.WeilPull.main | exact GlobalTheory.CompanionTheory.Ar.WeilPull.main | (intros; apply GlobalTheory.CompanionTheory.Ar.WeilPull.main <;> assumption)
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
namespace PositivityTheory.UnitarySelfGeneration
open PositivityTheory.UnitarySelfGeneration.Isomove
theorem lie_model_transport_isomorphism : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (X X' : Scheme.{0}) (e : X' ≅ X) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X) (ξ' : Sp Ω ⟶ X') (t : SAB H X) (t' : SAB H X') (m : SABMap t' t e.hom) (V : Type) [AddCommGroup V] [Module Ω V] (M : LieModel t.G ξ V), ξ' ≫ e.hom = ξ → ∃ M' : LieModel t'.G ξ' V, (∀ v, (M'.pt v).left ≫ m.φ = (M.pt v).left) ∧ (∀ n, FullTorsion t.G ξ n → FullTorsion t'.G ξ' n) ∧ (IsCptGen ξ → IsCptGen ξ') ∧ ∀ (q : Cpt ξ') (h : genPt ξ ⤳ e.hom q.1), regAt ξ' q = regAt ξ ⟨e.hom q.1, h⟩ ∧ (M'.lat q : Set V) = M.lat ⟨e.hom q.1, h⟩ ∧ ∀ n, (M'.htOm t'.PP.L n q : Set (Module.Dual Ω V)) = M.htOm t.PP.L n ⟨e.hom q.1, h⟩ := by
  intro E _ _ _ H X X' e Ω _ ξ ξ' t t' m V _ _ M hξ
  have hφ : IsGrpPullback t'.G t.G e.hom m.φ := m.cart
  haveI : IsIso m.φ := hφ.1.isIso_fst_of_isIso
  have φψ : m.φ ≫ inv m.φ = 𝟙 _ := IsIso.hom_inv_id _
  have ψφ : inv m.φ ≫ m.φ = 𝟙 _ := IsIso.inv_hom_id _
  have fg : e.hom ≫ e.inv = 𝟙 X' := e.hom_inv_id
  have gf : e.inv ≫ e.hom = 𝟙 X := e.inv_hom_id
  have hψw : inv m.φ ≫ t'.G.hom = t.G.hom ≫ e.inv := by
    rw [← cancel_mono e.hom, Category.assoc, Category.assoc, ← hφ.1.w, gf, Category.comp_id,
      ← Category.assoc, ψφ, Category.id_comp]
  have hψ : IsGrpPullback t.G t'.G e.inv (inv m.φ) := by
    refine IsGrpPullback.cancel hφ ?_ hψw
    rw [gf, ψφ]
    exact Isomove.grp_id t.G
  have hξ' : ξ ≫ e.inv = ξ' := by rw [← hξ, Category.assoc, fg, Category.comp_id]
  obtain ⟨M', hM⟩ := Isomove.model hφ hψ fg φψ hξ M
  have hM' : ∀ v, (M'.pt v).left ≫ m.φ = (M.pt v).left := by
    intro v
    rw [← hM v, Category.assoc, ψφ, Category.comp_id]
  have hW1 : ∀ (n : ℕ) (k : Type) [Field k] (z' : Sp k ⟶ X') (z : Sp k ⟶ X), z' ≫ e.hom = z →
      ∀ (a' b' : Over.mk z' ⟶ t'.G) (a b : Over.mk z ⟶ t.G) (c : kˣ), a'.left ≫ m.φ = a.left →
        b'.left ≫ m.φ = b.left → Out.WeilIs t.G t.PP.L (n : ℤ) a b (unitOn c) →
          Out.WeilIs t'.G t'.PP.L (n : ℤ) a' b' (unitOn c) := by
    intro n k _ z' z hz a' b' a b c ha hb hw
    subst hz
    exact (GlobalTheory.T.weil_pairing_pullback_iff E H X X' t t' e.hom m k z' a' b' a b n c ha hb).mpr hw
  have hW2 : ∀ (n : ℕ) (k : Type) [Field k] (z' : Sp k ⟶ X) (z : Sp k ⟶ X'), z' ≫ e.inv = z →
      ∀ (a' b' : Over.mk z' ⟶ t.G) (a b : Over.mk z ⟶ t'.G) (c : kˣ), a'.left ≫ inv m.φ = a.left →
        b'.left ≫ inv m.φ = b.left → Out.WeilIs t'.G t'.PP.L (n : ℤ) a b (unitOn c) →
          Out.WeilIs t.G t.PP.L (n : ℤ) a' b' (unitOn c) := by
    intro n k _ z' z hz a' b' a b c ha hb hw
    have hz2 : z' = z ≫ e.hom := by rw [← hz, Category.assoc, gf, Category.comp_id]
    subst hz2
    have ha' : a.left ≫ m.φ = a'.left := by rw [← ha, Category.assoc, ψφ, Category.comp_id]
    have hb' : b.left ≫ m.φ = b'.left := by rw [← hb, Category.assoc, ψφ, Category.comp_id]
    exact (GlobalTheory.T.weil_pairing_pullback_iff E H X X' t t' e.hom m k z a b a' b' n c ha' hb').mp hw
  refine ⟨M', hM', ?_, ?_, ?_⟩
  · intro n hT k _ i g' hpow
    have hy : (spMap i ≫ ξ') ≫ e.hom = spMap i ≫ ξ := by rw [Category.assoc, hξ]
    obtain ⟨a, ha⟩ := mv_push hφ.1.w hy g'
    obtain ⟨x, hx⟩ := hT k i a (mv_pow hφ hy ha hpow)
    obtain ⟨x', hx'⟩ := mv_push hψw hξ' x
    refine ⟨x', ?_⟩
    calc g'.left = (g'.left ≫ m.φ) ≫ inv m.φ := by rw [Category.assoc, φψ, Category.comp_id]
      _ = (spMap i ≫ x.left) ≫ inv m.φ := by rw [ha, hx]
      _ = spMap i ≫ x'.left := by rw [Category.assoc, hx']
  · intro hc
    have hsp : ∀ p : Cpt ξ', genPt ξ ⤳ e.hom p.1 := by
      intro p
      have h0 : genPt ξ = e.hom (genPt ξ') := by
        show ξ _ = e.hom (ξ' _)
        rw [← hξ]
        exact Scheme.Hom.comp_apply _ _ _
      rw [h0]
      exact p.2.map e.hom.continuous
    refine ⟨?_, ?_⟩
    · have key : ∀ ζ : Sp Ω ⟶ X, ξ' ≫ e.hom = ζ → Function.Bijective (Scheme.stalkClosedPointTo ζ).hom →
          Function.Bijective (Scheme.stalkClosedPointTo ξ').hom := by
        intro ζ hζ hb
        subst hζ
        rw [Scheme.stalkClosedPointTo_comp] at hb
        change Function.Bijective ((Scheme.stalkClosedPointTo ξ').hom ∘ (e.hom.stalkMap _).hom) at hb
        exact (Function.Bijective.of_comp_iff _ (ConcreteCategory.bijective_of_isIso (e.hom.stalkMap _))).mp hb
      exact key ξ hξ hc.bij
    · intro p a b hab
      obtain ⟨σ, -, h2, hbij⟩ := mv_stalk hξ p ⟨e.hom p.1, hsp p⟩ rfl
      obtain ⟨a0, rfl⟩ := (hbij inferInstance).2 a
      obtain ⟨b0, rfl⟩ := (hbij inferInstance).2 b
      have hab' : genMap ξ ⟨e.hom p.1, hsp p⟩ a0 = genMap ξ ⟨e.hom p.1, hsp p⟩ b0 := by
        rw [← h2]
        exact hab
      rw [hc.inj _ hab']
  · intro q h
    have hq2 : e.inv (e.hom q.1) = q.1 := by
      rw [← Scheme.Hom.comp_apply, e.hom_inv_id]
      rfl
    refine ⟨le_antisymm (mv_regAt_le (f := e.inv) hξ' ⟨e.hom q.1, h⟩ q hq2)
      (mv_regAt_le hξ q ⟨e.hom q.1, h⟩ rfl), ?_, ?_⟩
    · ext v
      constructor
      · intro hv
        exact Isomove.lat_le hφ gf hξ' hM' ⟨e.hom q.1, h⟩ q hq2 v hv
      · intro hv
        exact Isomove.lat_le hψ fg hξ hM q ⟨e.hom q.1, h⟩ rfl v hv
    · intro n
      ext w
      constructor
      · intro hw
        exact Isomove.htOm_le hφ hψ fg gf φψ ψφ hξ hM (hW1 n) q ⟨e.hom q.1, h⟩ rfl w hw
      · intro hw
        exact Isomove.htOm_le hψ hφ gf fg ψφ φψ hξ' hM' (hW2 n) ⟨e.hom q.1, h⟩ q hq2 w hw
end PositivityTheory.UnitarySelfGeneration
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.IsoMove
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (X X' : Scheme.{0}) (e : X' ≅ X) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X) (ξ' : Sp Ω ⟶ X') (t : SAB H X) (t' : SAB H X') (m : SABMap t' t e.hom) (V : Type) [AddCommGroup V] [Module Ω V] (M : LieModel t.G ξ V), ξ' ≫ e.hom = ξ → ∃ M' : LieModel t'.G ξ' V, (∀ v, (M'.pt v).left ≫ m.φ = (M.pt v).left) ∧ (∀ n, FullTorsion t.G ξ n → FullTorsion t'.G ξ' n) ∧ (IsCptGen ξ → IsCptGen ξ') ∧ ∀ (q : Cpt ξ') (h : genPt ξ ⤳ e.hom q.1), regAt ξ' q = regAt ξ ⟨e.hom q.1, h⟩ ∧ (M'.lat q : Set V) = M.lat ⟨e.hom q.1, h⟩ ∧ ∀ n, (M'.htOm t'.PP.L n q : Set (Module.Dual Ω V)) = M.htOm t.PP.L n ⟨e.hom q.1, h⟩ := by
  exact @PositivityTheory.UnitarySelfGeneration.lie_model_transport_isomorphism
