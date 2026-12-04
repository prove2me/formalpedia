-- Prove2me | Definitions.hex_d8.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitsAbs
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitsAbs
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T06:54:16.922594+00:00
-- url     : https://prove2.me/theorems/d8485458-1803-52ea-a94f-238635fd5339
-- title:
--   Units Abs
-- statement:
--   Definitions and structural lemmas for Units Abs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitsAbs.lean

import Mathlib
import Definitions.hex_6e.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_6c.hex_9a.Thm_CrystallineSemistableComparison_B_uJ_th
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
namespace GlobalTheory.CompanionTheory.FirstChernComparison
open CrystallineSemistableComparison.CH
universe w w' u v u' v' u'' v''
section Coh
variable {R : Type} [CommRing R] {Th : Type u} [Category.{v} Th] {Ec : Type u'} [Category.{v'} Ec]
  {C : Type u''} [Category.{v''} C]
end Coh
section Line
variable {X : Scheme.{0}}
theorem gamma_nat {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (y : Γ(Spec (CommRingCat.of A), ⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom ((Spec.map (CommRingCat.ofHom f)).appTop.hom y) =
      f ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom y) :=
  congrArg (fun k => k.hom y) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f))
theorem u_map (D : E.LineData X) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (a b : Spec (CommRingCat.of A) ⟶ D.Y) (h : a ≫ D.f = b ≫ D.f) (a' b' : Spec (CommRingCat.of B) ⟶ D.Y)
    (ha : a' = Spec.map (CommRingCat.ofHom f) ≫ a) (hb : b' = Spec.map (CommRingCat.ofHom f) ≫ b)
    (h' : a' ≫ D.f = b' ≫ D.f) :
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom (D.u a' b' h') =
      f ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom (D.u a b h)) := by
  subst ha hb
  rw [D.nat (Spec.map (CommRingCat.ofHom f)) a b h, ← gamma_nat]
  rfl
theorem u_square (D : E.LineData X) {U U' Q Q' : Type} [CommRing U] [CommRing U'] [CommRing Q] [CommRing Q']
    (m : U →+* U') (g : U →+* Q) (g' : U' →+* Q') (t : Q →+* Q') (comm : t.comp g = g'.comp m)
    (pT : Spec (CommRingCat.of U) ⟶ D.Y) (pT' : Spec (CommRingCat.of U') ⟶ D.Y)
    (h' : (Spec.map (CommRingCat.ofHom m) ≫ pT) ≫ D.f = pT' ≫ D.f)
    (h : (Spec.map (CommRingCat.ofHom t) ≫ Spec.map (CommRingCat.ofHom g) ≫ pT) ≫ D.f =
      (Spec.map (CommRingCat.ofHom g') ≫ pT') ≫ D.f) :
    (Scheme.ΓSpecIso (CommRingCat.of Q')).hom.hom (D.u _ _ h) =
      g' ((Scheme.ΓSpecIso (CommRingCat.of U')).hom.hom (D.u _ _ h')) := by
  refine u_map D g' _ _ h' _ _ ?_ rfl h
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, comm]
end Line
section Log
variable {l : ℕ} [Fact l.Prime]
end Log
section Pts
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* OC l}
  {C : Type 1} [Category.{0} C] {G : C ⥤ El (PX q κ)} {D : E.LineData X}
theorem pt_hom {T T' : C} (φ : T ⟶ T') :
    Spec.map (CommRingCat.ofHom (mapU (G.map φ).1.hom)) ≫ (G.obj T).2.1 = (G.obj T').2.1 :=
  congrArg Subtype.val (G.map φ).2
theorem lift_h (Λ : E.Lift G D) {T T' : C} (φ : T ⟶ T') :
    (Spec.map (CommRingCat.ofHom (mapU (G.map φ).1.hom)) ≫ Λ.p T) ≫ D.f = Λ.p T' ≫ D.f := by
  rw [Category.assoc, Λ.hp, Λ.hp]; exact pt_hom φ
end Pts
section Main
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* OC l}
  {C : Type 1} [Category.{0} C] {G : C ⥤ El (PX q κ)} {D : E.LineData X}
def tm (A : PAlg l) (n : ℕ) : A.A →* A.Acr n :=
  (A.toAcr n).toMonoidHom.comp (WittVector.teichmuller l)
variable (k : Bool) (n : ℕ)
abbrev gG (G : C ⥤ El (PX q κ)) : C ⥤ Thick (Lc (schFn q) κ k n) := G ⋙ gT (schFn q) κ k n
def lam (Λ : E.Lift G D) : CLift (gG k n G) D where
  p T := Spec.map (CommRingCat.ofHom (uJ k (G.obj T).1.obj n)) ≫ Λ.p T
  hp T := by
    rw [Category.assoc, Λ.hp]
    rfl
  w {T T'} φ := Units.map (tm (G.obj T').1.obj n) (Λ.w φ)
  hw {T T'} φ h := by
    have e := u_square D (mapU (G.map φ).1.hom) (uJ k (G.obj T).1.obj n) (uJ k (G.obj T').1.obj n)
      (Ideal.quotientMap _ (mapAcr (G.map φ).1.hom n) (jj_le k (G.map φ).1.hom n)) (uJ_map k (G.map φ).1.hom n)
      (Λ.p T) (Λ.p T') (lift_h Λ φ) h
    refine Eq.trans ?_ e.symm
    rw [← Λ.hw φ (lift_h Λ φ)]
    exact uJ_th k _ n (WittVector.teichmuller l (Λ.w φ).val) |>.symm
end Main
end GlobalTheory.CompanionTheory.FirstChernComparison


