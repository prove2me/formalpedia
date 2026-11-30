-- Prove2me | Definitions.hex_9f.hex_48.Def_Development_EtaleCohomology_CohomologicalPurity_OffContStepPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_OffContStepPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:38:55.377106+00:00
-- url     : https://prove2.me/theorems/9f487af8-117e-43f4-8b6d-52f95237f518
-- title:
--   Off Cont Step Pf
-- statement:
--   Definitions and structural lemmas for Off Cont Step Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContStepPf.lean

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.CohomologicalPurity
def OffContLoc : Prop := A1 → ∀ r : ℕ, OffContN r → ∀ (q : ℕ) {A B : Type} [CommRing A] [CommRing B]
  (φ : A →+* B) (x : Fin r → A) (f : A), IsUnit (q : A) → ∀ (J : Type) [SmallCategory J] [IsFiltered J]
  (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (t : D ⟶ (Functor.const J).obj (CommRingCat.of B)),
  IsColimit (Cocone.mk _ t) → (∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ) → ∀ n i : ℤ,
  HtOffCont q φ (Ideal.span (Set.range x) * Ideal.span {f}) D s t n i
def OffContMV : Prop := A1 → LeafBd → LeafExc → ∀ (q : ℕ) {A B : Type} [CommRing A] [CommRing B]
  (φ : A →+* B) (I1 I2 : Ideal A), IsUnit (q : A) → ∀ (J : Type) [SmallCategory J] [IsFiltered J]
  (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (t : D ⟶ (Functor.const J).obj (CommRingCat.of B)),
  IsColimit (Cocone.mk _ t) → (∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ) → ∀ i : ℤ,
  (∀ m, HtOffCont q φ I1 D s t m i) → (∀ m, HtOffCont q φ I2 D s t m i) →
  (∀ m, HtOffCont q φ (I1 * I2) D s t m i) → ∀ n : ℤ, HtOffCont q φ (I1 ⊔ I2) D s t n i
def excMap {X : Scheme.{0}} (U V : X.Opens) :
    opn (V.ι ⁻¹ᵁ U) ⟶ opn ((U ⊔ V).ι ⁻¹ᵁ U) :=
  opnMap (X.homOfLE (le_sup_right : V ≤ U ⊔ V)) _ _ (by
    intro x hx
    change ((U ⊔ V).ι).base ((X.homOfLE (le_sup_right : V ≤ U ⊔ V)).base x) ∈ U
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
    exact hx)
def OffExcMV : Prop := A1 → LeafExc → ∀ (q : ℕ) (X : Scheme.{0}) (U V : X.Opens), Exc q (excMap U V)
def OffChaseMV : Prop := LeafBd → (∀ (q : ℕ) (X : Scheme.{0}) (U V : X.Opens), Exc q (excMap U V)) →
  ∀ (q : ℕ) {A B : Type} [CommRing A] [CommRing B]
  (φ : A →+* B) (I1 I2 : Ideal A), IsUnit (q : A) → ∀ (J : Type) [SmallCategory J] [IsFiltered J]
  (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (t : D ⟶ (Functor.const J).obj (CommRingCat.of B)),
  IsColimit (Cocone.mk _ t) → (∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ) → ∀ i : ℤ,
  (∀ m, HtOffCont q φ I1 D s t m i) → (∀ m, HtOffCont q φ I2 D s t m i) →
  (∀ m, HtOffCont q φ (I1 * I2) D s t m i) → ∀ n : ℤ, HtOffCont q φ (I1 ⊔ I2) D s t n i
section DiagramChase₂
variable (q : ℕ) {J : Type} [SmallCategory J] (F : Jᵒᵖ ⥤ Arrow Spc) (P : Arrow Spc) (c : ∀ j, P ⟶ F.obj (op j))
def ContL (n i : ℤ) : Prop :=
  (∀ x : Ht q P.left n i, ∃ j, ∃ y, pull _ (c j).left (tw q i) n y = x) ∧
  ∀ j y, pull _ (c j).left (tw q i) n y = 0 → ∃ (k : J) (f : j ⟶ k), pull _ (F.map f.op).left (tw q i) n y = 0
def ContR (n i : ℤ) : Prop :=
  (∀ x : Ht q P.right n i, ∃ j, ∃ y, pull _ (c j).right (tw q i) n y = x) ∧
  ∀ j y, pull _ (c j).right (tw q i) n y = 0 → ∃ (k : J) (f : j ⟶ k), pull _ (F.map f.op).right (tw q i) n y = 0
def ContS (n i : ℤ) : Prop :=
  (∀ x : Hs q P n i, ∃ j, ∃ y, Hs.pull q (c j) n i y = x) ∧
  ∀ j y, Hs.pull q (c j) n i y = 0 → ∃ (k : J) (f : j ⟶ k), Hs.pull q (F.map f.op) n i y = 0
end DiagramChase₂
def PairFiveS : Prop := LeafBd → ∀ (q : ℕ) {J : Type} [SmallCategory J] [IsFiltered J] (F : Jᵒᵖ ⥤ Arrow Spc)
  (P : Arrow Spc) (c : ∀ j, P ⟶ F.obj (op j)), (∀ j k (f : j ⟶ k), c k ≫ F.map f.op = c j) →
  (∀ j, Mono (F.obj (op j)).hom) → Mono P.hom → ∀ i : ℤ, (∀ m, ContL q F P c m i) → (∀ m, ContR q F P c m i) →
  ∀ n, ContS q F P c n i
def PairFiveR : Prop := LeafBd → ∀ (q : ℕ) {J : Type} [SmallCategory J] [IsFiltered J] (F : Jᵒᵖ ⥤ Arrow Spc)
  (P : Arrow Spc) (c : ∀ j, P ⟶ F.obj (op j)), (∀ j k (f : j ⟶ k), c k ≫ F.map f.op = c j) →
  (∀ j, Mono (F.obj (op j)).hom) → Mono P.hom → ∀ i : ℤ, (∀ m, ContL q F P c m i) → (∀ m, ContS q F P c m i) →
  ∀ n, ContR q F P c n i
def OffChaseGeo : Prop := PairFiveS → PairFiveR → OffChaseMV
end LateralTheory.CohomologicalPurity


