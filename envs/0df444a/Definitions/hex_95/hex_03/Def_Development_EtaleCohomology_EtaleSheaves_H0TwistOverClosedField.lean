-- Prove2me | Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
-- name    : Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:15:01.351138+00:00
-- url     : https://prove2.me/theorems/9503b55f-0d87-5fe3-bbb3-38ebc7770c71
-- title:
--   H0 Twist Over Closed Field
-- statement:
--   Definitions and structural lemmas for H0 Twist Over Closed Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H0TwistOverClosedField.lean

import Definitions.hex_bd.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterEFour
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.E.E4
def Hyps : Prop :=
  A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11 ∧ B1 ∧ B2 ∧ B3 ∧ B4 ∧ B5 ∧ B7 ∧ C1 ∧ C2 ∧ C3 ∧ C4 ∧ C5 ∧
    D1 ∧ D2 ∧ D3 ∧ E1 ∧ E2 ∧ E3
abbrev Sp (A : Type) [CommRing A] : Scheme.{0} := Spec (CommRingCat.of A)
abbrev pl (q : ℕ) (i : ℤ) {Y X : Scheme.{0}} (f : Y ⟶ X) (m : ℤ) : Ht q (sch.obj X) m i →+ Ht q (sch.obj Y) m i :=
  pull (ZMod q) (sch.map f) (tw q i) m
def IsCurve {Ω : Type} [Field Ω] {C : Scheme.{0}} (c : C ⟶ Sp Ω) : Prop :=
  IsIntegral C ∧ IsProper c ∧ SmoothOfRelativeDimension 1 c
def SmP {Y B : Scheme.{0}} (p : Y ⟶ B) (V : B.Opens) : Prop := IsProper p ∧ Smooth (p ∣_ V)
abbrev fibMap {Y1 Y0 B S : Scheme.{0}} (g : Y1 ⟶ Y0) (p : Y0 ⟶ B) (s : S ⟶ B) : pullback (g ≫ p) s ⟶ pullback p s :=
  pullback.map (g ≫ p) s p s g (𝟙 _) (𝟙 _) (by simp) (by simp)
def H0TwistOverClosedField : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (Ω : Type) [Field Ω] [IsAlgClosed Ω], IsUnit (q : Ω) → ∀ i : ℤ,
  Finite (Ht q (sp Ω) 0 i) ∧ ∀ {X : Scheme.{0}} [ConnectedSpace X] (c : X ⟶ Sp Ω), Function.Bijective (pl q i c 0)
def LeafPt : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (k : Type) [Field k] [IsAlgClosed k], IsUnit (q : k) →
  ∀ {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ Sp k) [IsProper p], topologicalKrullDim X ≤ 0 → ∀ n i : ℤ,
  Finite (Ht q (sch.obj X) n i)
def LeafComp : Prop := Hyps → ∀ (q : ℕ) (k : Type) [Field k] {X : Scheme.{0}} (p : X ⟶ Sp k) [IsProper p] (n i : ℤ),
  (∀ (Z : Scheme.{0}) (ι : Z ⟶ X), IsClosedImmersion ι → IsIntegral Z → Finite (Ht q (sch.obj Z) n i)) →
  ∃ (Y : Scheme.{0}) (f : Y ⟶ X), IsProper f ∧ Surjective f ∧ Finite (Ht q (sch.obj Y) n i)
def LeafDesc : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (k : Type) [Field k], IsUnit (q : k) →
  ∀ {Y X : Scheme.{0}} (p : X ⟶ Sp k) [IsProper p] (f : Y ⟶ X) [IsProper f] [Surjective f] (i : ℤ), Eqv _ (cechAug f) (tw q i)
def LeafSS : Prop := Hyps → ∀ (R : Type) [CommRing R] (F : Shv R) {Y X : Scheme.{0}} (f : Y ⟶ X) [IsProper f] (n : ℤ),
  Eqv R (cechAug f) F → (∀ (Z : Scheme.{0}) (g : Z ⟶ X), IsProper g → ∀ m < n, Finite (H R (sch.obj Z) F m)) →
  Finite (pull R (sch.map f) F n).ker
def LeafUnits : Prop := ∀ (q : ℕ) [NeZero q] (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDedekindDomain B]
  [Algebra k B] [Algebra.FiniteType k B], Finite (Bˣ ⧸ (powMonoidHom q : Bˣ →* Bˣ).range)
def LeafPic : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDedekindDomain B]
  [Algebra k B] [Algebra.FiniteType k B], IsUnit (q : k) → Finite {c : CommRing.Pic B // c ^ q = 1}
def LeafKum : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B],
  IsUnit (q : k) → Finite (Bˣ ⧸ (powMonoidHom q : Bˣ →* Bˣ).range) → Finite {c : CommRing.Pic B // c ^ q = 1} →
  ∀ i : ℤ, Finite (Ht q (sp B) 1 i)
def LeafCurve : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (Ω : Type) [Field Ω] [IsAlgClosed Ω], IsUnit (q : Ω) → ∀ i : ℤ,
  (∀ (B : Type) [CommRing B] [IsDedekindDomain B] [Algebra Ω B] [Algebra.FiniteType Ω B], Finite (Ht q (sp B) 1 i)) →
  ∀ {C : Scheme.{0}} (c : C ⟶ Sp Ω), IsCurve c → Finite (Ht q (sch.obj C) 1 i) ∧ Finite (Ht q (sch.obj C) 2 i) ∧
    ∀ m : ℤ, 3 ≤ m → Subsingleton (Ht q (sch.obj C) m i)
def LeafKill : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (Ω : Type) [Field Ω] [IsAlgClosed Ω], IsUnit (q : Ω) →
  ∀ {C : Scheme.{0}} (c : C ⟶ Sp Ω), IsCurve c → ∀ m i : ℤ, 0 < m → Finite (Ht q (sch.obj C) m i) →
  ∃ (C' : Scheme.{0}) (γ : C' ⟶ C), IsCurve (γ ≫ c) ∧ Surjective γ ∧ pl q i γ m = 0
def Family {k Ω : Type} [Field k] [Field Ω] (X : Scheme.{0}) {C0 C1 C2 : Scheme.{0}} (c0 : C0 ⟶ Sp Ω) (γ1 : C1 ⟶ C0)
    (γ2 : C2 ⟶ C1) : Prop :=
  ∃ (B W Y0 Y1 Y2 : Scheme.{0}) (b : B ⟶ Sp k) (ι : W ⟶ B) (V : B.Opens) (p : Y0 ⟶ B) (g1 : Y1 ⟶ Y0) (g2 : Y2 ⟶ Y1)
    (h : Y0 ⟶ X) (s : Sp Ω ⟶ B) (u0 : C0 ⟶ Y0) (u1 : C1 ⟶ Y1) (u2 : C2 ⟶ Y2),
    IsIntegral B ∧ IsProper b ∧ IsClosedImmersion ι ∧ (V : Set B) = (Set.range ι)ᶜ ∧ Set.range s ⊆ V ∧
    SmP p V ∧ SmP (g1 ≫ p) V ∧ SmP (g2 ≫ g1 ≫ p) V ∧ IsProper (g2 ≫ g1 ≫ h) ∧ Surjective (g2 ≫ g1 ≫ h) ∧
    topologicalKrullDim B < topologicalKrullDim X ∧
    topologicalKrullDim (pullback p ι : Scheme.{0}) < topologicalKrullDim X ∧
    IsPullback u0 c0 p s ∧ IsPullback u1 (γ1 ≫ c0) (g1 ≫ p) s ∧ IsPullback u2 (γ2 ≫ γ1 ≫ c0) (g2 ≫ g1 ≫ p) s ∧
    γ1 ≫ u0 = u1 ≫ g1 ∧ γ2 ≫ u1 = u2 ≫ g2
def LeafGeo : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ Sp k) [IsProper p],
  0 < topologicalKrullDim X → ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω) (C0 : Scheme.{0})
    (c0 : C0 ⟶ Sp Ω), IsCurve c0 ∧ ∀ (C1 C2 : Scheme.{0}) (γ1 : C1 ⟶ C0) (γ2 : C2 ⟶ C1), IsCurve (γ1 ≫ c0) →
      IsCurve (γ2 ≫ γ1 ≫ c0) → Surjective γ1 → Surjective γ2 → Family (k := k) X c0 γ1 γ2
def LeafSpec : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (k : Type) [Field k], IsUnit (q : k) → ∀ (i : ℤ)
  {B Y0 Y1 : Scheme.{0}} [IsIntegral B] (_ : B ⟶ Sp k) (V : B.Opens) (p : Y0 ⟶ B) (g : Y1 ⟶ Y0), SmP p V → SmP (g ≫ p) V →
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (s : Sp Ω ⟶ B), Set.range s ⊆ V →
  ∀ {C0 C1 : Scheme.{0}} (c0 : C0 ⟶ Sp Ω) (γ : C1 ⟶ C0) (u0 : C0 ⟶ Y0) (u1 : C1 ⟶ Y1),
    IsPullback u0 c0 p s → IsPullback u1 (γ ≫ c0) (g ≫ p) s → γ ≫ u0 = u1 ≫ g →
  ∀ (A : Type) [CommRing A] (t : Sp A ⟶ B), SH A → Set.range t ⊆ V →
    (∀ m, Subsingleton (Ht q (sch.obj C0) m i) → Subsingleton (Ht q (sch.obj (pullback p t)) m i)) ∧
    (∀ m, pl q i γ m = 0 → pl q i (fibMap g p t) m = 0) ∧
    (Function.Bijective (pl q i (γ ≫ c0) 0) → Function.Bijective (pl q i (pullback.snd (g ≫ p) t) 0))
def LeafGhost : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (k : Type) [Field k], IsUnit (q : k) → ∀ (i : ℤ)
  {B W Y0 Y1 Y2 : Scheme.{0}} (_ : B ⟶ Sp k) (ι : W ⟶ B) [IsClosedImmersion ι] (V : B.Opens), (V : Set B) = (Set.range ι)ᶜ →
  ∀ (p : Y0 ⟶ B) (g1 : Y1 ⟶ Y0) (g2 : Y2 ⟶ Y1), IsProper p → IsProper (g1 ≫ p) → IsProper (g2 ≫ g1 ≫ p) →
  (∀ (A : Type) [CommRing A] (t : Sp A ⟶ B), SH A → Set.range t ⊆ V →
    (∀ m, 3 ≤ m → Subsingleton (Ht q (sch.obj (pullback p t)) m i)) ∧ pl q i (fibMap g1 p t) 2 = 0 ∧
    pl q i (fibMap g2 (g1 ≫ p) t) 1 = 0 ∧ Function.Bijective (pl q i (pullback.snd (g2 ≫ g1 ≫ p) t) 0)) →
  ∀ (n : ℤ) (a : Ht q (sch.obj Y0) n i), pl q i (pullback.fst p ι) n a = 0 →
    ∃ b : Ht q (sch.obj B) n i, pl q i (g2 ≫ g1 ≫ p) n b = pl q i (g2 ≫ g1) n a
end LateralTheory.E.E4
end


