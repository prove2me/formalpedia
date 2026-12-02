-- Prove2me | Definitions.hex_c2.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_KerLocPf
-- name    : Development_EtaleCohomology_EtaleSheaves_KerLocPf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T09:44:34.036689+00:00
-- url     : https://prove2.me/theorems/c28ff1eb-29ae-57de-84dd-b62a5ec506f5
-- title:
--   Ker Loc Pf
-- statement:
--   Definitions and structural lemmas for Ker Loc Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KerLocPf.lean

import Definitions.hex_03.hex_2e.Def_Development_EtaleCohomology_EtaleSheaves_LocalDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescLocPf
namespace LateralTheory.E.KerLocPf
def KillKer : Prop := Hyp → ∀ (q : ℕ) [NeZero q] (i n : ℤ) {A Y : CommRingCat.{0}} (φ : A ⟶ Y), IsUnit (q : A) →
  ∀ P : ∀ C : CommRingCat.{0}, (A ⟶ C) → Prop, PushClosed P → EtClosed P →
  (∀ m < n, ∀ (C : CommRingCat.{0}) (c : A ⟶ C), P C c → BCn q i m φ c) →
  ∀ (D : CommRingCat.{0}) (d : A ⟶ D), P D d → LocPts q i φ d →
  ∀ (Y' : CommRingCat.{0}) (w : Y ⟶ Y') (φ' : D ⟶ Y'), IsPushout φ d w φ' →
  ∀ x : H (ZMod q) (sch.obj (Spec D)) (tw q i) n, pull _ (sch.map (Spec.map φ')) (tw q i) n x = 0 →
  ∃ (E : CommRingCat.{0}) (e : D ⟶ E) (Y'' : CommRingCat.{0}) (u : Y' ⟶ Y'') (φ'' : E ⟶ Y''),
    Et e ∧ SpS e ∧ P E (d ≫ e) ∧ IsPushout φ' e u φ'' ∧
    pull _ (sch.map (Spec.map e)) (tw q i) n x = 0
def PtsEt : Prop := Hyp → ∀ (q : ℕ) [NeZero q] (i : ℤ) {A Y D E : CommRingCat.{0}} (φ : A ⟶ Y) (d : A ⟶ D) (e : D ⟶ E),
  IsUnit (q : A) → LocPts q i φ d → Et e → LocPts q i φ (d ≫ e)
def TruncKer : Prop := Hyp → ∀ (q : ℕ) [NeZero q] (i n : ℤ) {A Y : CommRingCat.{0}} (φ : A ⟶ Y), IsUnit (q : A) →
  ∀ P : ∀ C : CommRingCat.{0}, (A ⟶ C) → Prop, PushClosed P → EtClosed P →
  (∀ m < n, ∀ (C : CommRingCat.{0}) (c : A ⟶ C), P C c → BCn q i m φ c) →
  ∀ (D : CommRingCat.{0}) (d : A ⟶ D), P D d →
  ∀ (Y' : CommRingCat.{0}) (w : Y ⟶ Y') (φ' : D ⟶ Y'), IsPushout φ d w φ' →
  ∀ (E : CommRingCat.{0}) (e : D ⟶ E) (Y'' : CommRingCat.{0}) (u : Y' ⟶ Y'') (φ'' : E ⟶ Y''),
    Et e → SpS e → P E (d ≫ e) → IsPushout φ' e u φ'' →
  (∀ m : ℤ, m + 1 = n → Function.Surjective (pull _ (sch.map (Spec.map φ')) (tw q i) m)) →
  (∀ m : ℤ, m + 1 = n → Function.Surjective (pull _ (sch.map (Spec.map φ'')) (tw q i) m)) →
  ∀ x : H (ZMod q) (sch.obj (Spec D)) (tw q i) n,
    pull _ (sch.map (Spec.map φ')) (tw q i) n x = 0 → pull _ (sch.map (Spec.map e)) (tw q i) n x = 0 → x = 0
end LateralTheory.E.KerLocPf


