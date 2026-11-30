-- Prove2me | Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTangentChartOfIsUnivChart
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTangentChartOfIsUnivChart
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T08:14:26.953402+00:00
-- url     : https://prove2.me/theorems/aed6c18d-6b57-43c3-bc46-0427cd8c1b1a
-- title:
--   Is Tangent Chart Of Is Univ Chart
-- statement:
--   Definitions and structural lemmas for Is Tangent Chart Of Is Univ Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsTangentChartOfIsUnivChart.lean

import Mathlib
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d4.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLin
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_b0.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_EigenLatticeRankLie
import Theorems.hex_3f.hex_eb.Thm_GlobalTheory_exists_mulEquiv_of_isGrpPullback
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback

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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
namespace GlobalTheory.LieLatCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeRankLie
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (OAct Host Datum SAB SABMap DetCond LieMult IsLieEigen epsPt epsScale Sp)
attribute [local instance] Over.cartesianMonoidalCategory
section Lattice
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G] {n : ℕ}
  {x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin n) m) ⟶ G}
section SqZero
variable {M : Type} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
theorem ker_fst_sq : (RingHom.ker (TrivSqZeroExt.fstHom R R M)) ^ (1 + 1) = ⊥ := by
  rw [← le_bot_iff, pow_two, Ideal.mul_le]
  intro a ha b hb
  have ha0 : a.fst = 0 := ha
  have hb0 : b.fst = 0 := hb
  rw [Ideal.mem_bot, show a = TrivSqZeroExt.inr a.snd from TrivSqZeroExt.ext ha0 rfl,
    show b = TrivSqZeroExt.inr b.snd from TrivSqZeroExt.ext hb0 rfl, TrivSqZeroExt.inr_mul_inr]
def modLift (c : Fin n → M) : JetR R (Fin n) 1 →ₐ[R] TrivSqZeroExt R M :=
  jetLift R (RingHom.ker (TrivSqZeroExt.fstHom R R M)) ker_fst_sq (fun j => TrivSqZeroExt.inr (c j))
    (fun j => TrivSqZeroExt.fst_inr R (c j))
end SqZero
variable {S : Type} [CommRing S] [Algebra R S]
variable (R S) in

def dualAlg : DualNumber R →ₐ[R] DualNumber S :=
  { dualMapR (algebraMap R S) with
    commutes' := fun r => by ext <;> simp [dualMapR, TrivSqZeroExt.algebraMap_eq_inl'] }
end Lattice
section Tangent
def ChartBC {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : Over (Spec (CommRingCat.of R))) [GrpObj G]
    (n : ℕ) (x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin n) m) ⟶ G) : Prop :=
  ∃ x' : ∀ m : ℕ, sp (R₀ := S) (JetR S (Fin n) m) ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj G,
    IsUnivChart _ n x' ∧ ∀ c : Fin n → R,
      (tvec (x := x') (φ ∘ c)).left ≫ pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom (dualMapR φ)) ≫ (tvec (x := x) c).left
def IsTangentChart {R : Type} [CommRing R] (G : Over (Spec (CommRingCat.of R))) [GrpObj G] (n : ℕ)
    (x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin n) m) ⟶ G) : Prop :=
  (∀ c, IsTan (tvec (x := x) c)) ∧ (∀ w, IsTan w → ∃! c, w = tvec (x := x) c) ∧
    ∀ c c', tvec (x := x) (c + c') = tvec (x := x) c * tvec (x := x) c'
def ChartBCOne {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : Over (Spec (CommRingCat.of R))) [GrpObj G]
    (n : ℕ) (x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin n) m) ⟶ G) : Prop :=
  ∃ x' : ∀ m : ℕ, sp (R₀ := S) (JetR S (Fin n) m) ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj G,
    IsTangentChart _ n x' ∧ ∀ c : Fin n → R,
      (tvec (x := x') (φ ∘ c)).left ≫ pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom (dualMapR φ)) ≫ (tvec (x := x) c).left
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G] {n : ℕ}
  {x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin n) m) ⟶ G}
def CoordBC (hx : IsUnivChart G n x) (S : Type) [CommRing S] [Algebra R S] : Prop :=
  (∀ c : Fin n → S, spMap (fstOver R S) ≫ tvecOver x c = 1) ∧
  (∀ w : sp (R₀ := R) (DualNumber S) ⟶ G, spMap (fstOver R S) ≫ w = 1 → ∃! c : Fin n → S, w = tvecOver x c) ∧
  (∀ c c' : Fin n → S, tvecOver x (c + c') = tvecOver x c * tvecOver x c') ∧
  (∀ (s : S) (c : Fin n → S), tvecOver x (s • c) = spMap (scaleOver R s) ≫ tvecOver x c) ∧
  ∀ (f : G ⟶ G) [IsMonHom f] (c : Fin n → S), tvecOver x c ≫ f = tvecOver x (extendLin S (tmap hx f) c)
variable {S : Type} [CommRing S] [Algebra R S]
variable (G S) in
theorem exists_push (P : Type) [CommRing P] [Algebra S P] [Algebra R P] [IsScalarTower R S P] :
    ∃ e : (sp (R₀ := S) P ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj G) ≃*
        (sp (R₀ := R) P ⟶ G), ∀ y, (e y).left = y.left ≫ pullback.fst _ _ :=
  exists_mulEquiv_of_isGrpPullback (Geo.Tor.isGrpPullback_pullback G _) _ _ (by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq])
variable (G S) in

def push (P : Type) [CommRing P] [Algebra S P] [Algebra R P] [IsScalarTower R S P] :
    (sp (R₀ := S) P ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj G) ≃*
      (sp (R₀ := R) P ⟶ G) := (exists_push G S P).choose
def TanBCOne : Prop :=
  ∀ (R S : Type) [CommRing R] [IsLocalRing R] [CommRing S] (φ : R →+* S)
    (G : Over (Spec (CommRingCat.of R))) [GrpObj G] (n : ℕ) (x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin n) m) ⟶ G),
    IsUnivChart G n x → ChartBCOne φ G n x
end Tangent
section Rank
def under {S X : Scheme.{0}} {G : Over S} {a : X ⟶ S} (y : Over.mk a ⟶ G) : X ⟶ G.left := y.left
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G] {n : ℕ}
  {x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin n) m) ⟶ G}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H)
variable {V : Type} [CommRing V] [IsDomain V]
def GenericDet (t' : SAB H (Spec (CommRingCat.of (FractionRing V)))) (ρ : V) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra (FractionRing V) k],
    DetCond D t'.act (Spec.map (CommRingCat.ofHom (algebraMap (FractionRing V) k)))
      (algebraMap (FractionRing V) k (algebraMap V (FractionRing V) ρ))
variable {t : SAB H (Spec (CommRingCat.of V))} {t' : SAB H (Spec (CommRingCat.of (FractionRing V)))}
def RankWhen (C : ∀ (V : Type) [CommRing V], ℕ → V → Prop) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (V : Type) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [CharZero V]
    (G : SAB H (Spec (CommRingCat.of V))) (t' : SAB H (Spec (CommRingCat.of (FractionRing V))))
    (_m : SABMap t' G (Spec.map (CommRingCat.ofHom (algebraMap V (FractionRing V)))))
    (n : ℕ) (xc : ∀ m : ℕ, sp (R₀ := V) (JetR V (Fin n) m) ⟶ G.G) (hx : IsUnivChart G.G n xc) (χ : 𝓞 E →+* V) (ρ : V),
    C V H.d ρ → GenericDet D t' ρ →
    letI : ∀ a, IsMonHom (G.act.act a) := G.act.hom
    (χ H.rt = ρ → Module.finrank V (eigLat hx G.act.act χ) = D.p) ∧
      (χ H.rt ≠ ρ → Module.finrank V (eigLat hx G.act.act χ) = D.q)
def RankRoot : Prop := RankWhen fun V _ d ρ => ρ ^ 2 = -(d : V)
def RankOffRoot : Prop := RankWhen fun V _ d ρ => ρ ^ 2 ≠ -(d : V)
end Rank
end GlobalTheory.LieLatCompare


