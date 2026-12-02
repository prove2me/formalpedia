-- Prove2me | Definitions.hex_36.hex_bc.Def_Development_EtaleCohomology_EtaleSheaves_KillKerPf
-- name    : Development_EtaleCohomology_EtaleSheaves_KillKerPf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T15:47:22.822984+00:00
-- url     : https://prove2.me/theorems/36bc8fcf-c7d6-5786-b7c0-564bba99395b
-- title:
--   Kill Ker Pf
-- statement:
--   Definitions and structural lemmas for Kill Ker Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KillKerPf.lean

import Definitions.hex_c2.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_KerLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescLocPf LateralTheory.E.KerLocPf
namespace LateralTheory.E.KillKerPf
def KillAt : Prop := Hyp → ∀ (q : ℕ) [NeZero q] (i n : ℤ) {A Y : CommRingCat.{0}} (φ : A ⟶ Y), IsUnit (q : A) →
  ∀ (D : CommRingCat.{0}) (d : A ⟶ D), LocPts q i φ d →
  ∀ (Y' : CommRingCat.{0}) (w : Y ⟶ Y') (φ' : D ⟶ Y'), IsPushout φ d w φ' →
  ∀ x : H (ZMod q) (sch.obj (Spec D)) (tw q i) n, pull _ (sch.map (Spec.map φ')) (tw q i) n x = 0 →
  ∀ r : Ideal D, r.IsPrime → ∃ (E : CommRingCat.{0}) (e : D ⟶ E), Et e ∧
    (∃ Q : Ideal E, Q.IsPrime ∧ Q.comap e.hom = r) ∧ pull _ (sch.map (Spec.map e)) (tw q i) n x = 0
def EtGlue : Prop := Coprod → ∀ (q : ℕ) [NeZero q] (i n : ℤ) (D : CommRingCat.{0})
  (x : H (ZMod q) (sch.obj (Spec D)) (tw q i) n),
  (∀ r : Ideal D, r.IsPrime → ∃ (E : CommRingCat.{0}) (e : D ⟶ E), Et e ∧
    (∃ Q : Ideal E, Q.IsPrime ∧ Q.comap e.hom = r) ∧ pull _ (sch.map (Spec.map e)) (tw q i) n x = 0) →
  ∃ (E : CommRingCat.{0}) (e : D ⟶ E), Et e ∧ SpS e ∧ pull _ (sch.map (Spec.map e)) (tw q i) n x = 0
end LateralTheory.E.KillKerPf


