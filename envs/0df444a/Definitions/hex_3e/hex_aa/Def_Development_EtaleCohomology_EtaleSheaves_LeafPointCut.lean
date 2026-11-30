-- Prove2me | Definitions.hex_3e.hex_aa.Def_Development_EtaleCohomology_EtaleSheaves_LeafPointCut
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafPointCut
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:30:23.572175+00:00
-- url     : https://prove2.me/theorems/3eaacf31-d81a-5c18-87e3-472b5569e3a7
-- title:
--   Leaf Point Cut
-- statement:
--   Definitions and structural lemmas for Leaf Point Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPointCut.lean

import Definitions.hex_ad.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_CupUnitChernKummerLaws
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
namespace LateralTheory.E.E8
def RatModel {k : Type} [Field k] {P : Scheme.{0}} (r : P ⟶ Spec (CommRingCat.of k)) (d : ℕ) : Prop :=
  ∃ (V : P.Opens) (e : V.toScheme ⟶ 𝔸(Fin d; Spec (CommRingCat.of k))), IsOpenImmersion e ∧ Nonempty V ∧
    e ≫ (𝔸(Fin d; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k)) = V.ι ≫ r
def LeafPointModel : Prop := Base → ∀ (q : ℕ) [NeZero q] (k : Type) [Field k] [IsAlgClosed k], IsUnit (q : k) → ∀ d : ℕ,
  ∃ (P : Scheme.{0}) (_ : IsIntegral P) (r : P ⟶ Spec (CommRingCat.of k)) (_ : IsProper r)
    (_ : SmoothOfRelativeDimension d r), RatModel r d ∧
    ∀ (y : Spec (CommRingCat.of k) ⟶ P) (_ : y ≫ r = 𝟙 _) (W : P.Opens), (W : Set P) = (Set.range y)ᶜ →
      ∃ c : Ht q (sch.obj P) (2 * d) d, pull _ (sch.map W.ι) _ _ c = 0 ∧ addOrderOf c = q
def LeafPointTransfer : Prop := Base → ∀ (q : ℕ) [NeZero q] (k : Type) [Field k] [IsAlgClosed k], IsUnit (q : k) →
  ∀ {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] (d : ℕ) [SmoothOfRelativeDimension d p]
    {P : Scheme.{0}} [IsIntegral P] (r : P ⟶ Spec (CommRingCat.of k)) [IsProper r] [SmoothOfRelativeDimension d r],
  RatModel r d →
  ∃ (x : Spec (CommRingCat.of k) ⟶ X) (_ : x ≫ p = 𝟙 _) (U : X.Opens) (_ : (U : Set X) = (Set.range x)ᶜ)
    (y : Spec (CommRingCat.of k) ⟶ P) (_ : y ≫ r = 𝟙 _) (W : P.Opens) (_ : (W : Set P) = (Set.range y)ᶜ)
    (T : Ht q (sch.obj X) (2 * d) d →+ Ht q (sch.obj P) (2 * d) d),
    ∀ c' : Ht q (sch.obj P) (2 * d) d, pull _ (sch.map W.ι) _ _ c' = 0 →
      ∃ c : Ht q (sch.obj X) (2 * d) d, pull _ (sch.map U.ι) _ _ c = 0 ∧ T c = c'
end LateralTheory.E.E8
end


