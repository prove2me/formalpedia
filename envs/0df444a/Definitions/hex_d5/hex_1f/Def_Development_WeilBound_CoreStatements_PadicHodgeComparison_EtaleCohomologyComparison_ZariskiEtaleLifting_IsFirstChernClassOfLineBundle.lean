-- Prove2me | Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:26:26.685747+00:00
-- url     : https://prove2.me/theorems/d51ff6e4-5217-575e-af56-b32fccb7f736
-- title:
--   Is First Chern Class Of Line Bundle
-- statement:
--   Definitions and structural lemmas for Is First Chern Class Of Line Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/IsFirstChernClassOfLineBundle.lean

import Mathlib
import Definitions.hex_cb.hex_c6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_IsFirstChernClassOfLineBundle
import Definitions.hex_d0.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapAcrFromBase
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.B
open CH E
def dlog {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J) (N : ℕ) (v : B) : B :=
  ∑ k ∈ Finset.range N, (-1) ^ k * (k.factorial : B) * δ.dpow (k + 1) (v - 1)
variable {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {b : Base} {ht : b.t = 1}
  {κ : O →+* b.R ⧸ b.I} {C : Type 1} [Category.{0} C] (G : C ⥤ Thick ((schFn q).cr b ht κ)) (D : LineData X)
def thPt (T : Thick ((schFn q).cr b ht κ)) : Spec (CommRingCat.of (T.B ⧸ T.J)) ⟶ X := T.y.1.2
def thSp {T T' : Thick ((schFn q).cr b ht κ)} (φ : T ⟶ T') :
    Spec (CommRingCat.of (T'.B ⧸ T'.J)) ⟶ Spec (CommRingCat.of (T.B ⧸ T.J)) :=
  Spec.map (CommRingCat.ofHom (Ideal.quotientMap T'.J φ.φ φ.hle))
structure CLift where
  p : ∀ T : C, Spec (CommRingCat.of ((G.obj T).B ⧸ (G.obj T).J)) ⟶ D.Y
  hp : ∀ T : C, p T ≫ D.f = thPt (G.obj T)
  w : ∀ {T T' : C}, (T ⟶ T') → ((G.obj T').B)ˣ
  hw : ∀ {T T' : C} (φ : T ⟶ T') (h : (thSp (G.map φ) ≫ p T) ≫ D.f = p T' ≫ D.f),
    Ideal.Quotient.mk (G.obj T').J (w φ) =
      (Scheme.ΓSpecIso (CommRingCat.of ((G.obj T').B ⧸ (G.obj T').J))).hom.hom (D.u (thSp (G.map φ) ≫ p T) (p T') h)
variable {G D}
def CLift.r (Λ : CLift G D) (s : ComposableArrows C 2) : ((G.obj (s.obj (Fin.last 2))).B)ˣ :=
  Units.map (G.map (s.map' 1 2)).φ.toMonoidHom (Λ.w (s.map' 0 1)) * Λ.w (s.map' 1 2) * (Λ.w (s.map' 0 2))⁻¹
def CLift.coc (Λ : CLift G D) {R : Type} [CommRing R] (c : R →+* b.R) (N : ℕ) : Cn (G ⋙ OM _ c) 2 :=
  fun s => (dlog (G.obj (s.obj (Fin.last 2))).δ N (Λ.r s).val : (G.obj (s.obj (Fin.last 2))).B)
variable (D) in

def IsFirstChernClassOfLineBundle {R : Type} [CommRing R] (c : R →+* b.R) (N : ℕ) (x : H (OM ((schFn q).cr b ht κ) c) 2) : Prop :=
  ∀ (C : Type 1) [Category.{0} C] (G : C ⥤ Thick ((schFn q).cr b ht κ)) (Λ : CLift G D),
    ∃ hz : d _ 2 (Λ.coc c N) = 0, (cx _).cls _ hz = (Mor.restrict (OM _ c) G).pull 2 x
variable {l : ℕ} [Fact l.Prime]
variable (q D) in

def IsFirstChernFamily (κ : O →+* OC l) (k : Bool) (x : ∀ n, Hc (schFn q) κ k n 2) : Prop :=
  ∀ n, IsFirstChernClassOfLineBundle (q := q) (b := bs l k n) (ht := rfl) (κ := κb κ k n) D ((PAlg.base l).cris n) (l * n) (x n)
variable (l) in

def FirstChernCompatible : Prop := ∀ {O : Type} [CommRing O] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of O)) (κ : O →+* OC l) (k : Bool)
  (D : LineData X) (x : ∀ n, Hc (schFn q) κ k n 2), IsFirstChernFamily q D κ k x → E.IsFirstChernClassOfLineBundle q κ D fun n => β (schFn q) κ k n 2 (x n)
end CrystallineSemistableComparison.B


