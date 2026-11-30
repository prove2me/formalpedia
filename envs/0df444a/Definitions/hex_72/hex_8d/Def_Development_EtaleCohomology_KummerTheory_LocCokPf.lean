-- Prove2me | Definitions.hex_72.hex_8d.Def_Development_EtaleCohomology_KummerTheory_LocCokPf
-- name    : Development_EtaleCohomology_KummerTheory_LocCokPf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:21:27.189193+00:00
-- url     : https://prove2.me/theorems/728d176f-ad05-5c72-bd40-c4010b5dd988
-- title:
--   Loc Cok Pf
-- statement:
--   Definitions and structural lemmas for Loc Cok Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LocCokPf.lean

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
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
namespace LateralTheory.KummerTheory.LHCut
def AffNbhd : Prop := ∀ {R : CommRingCat.{0}} (U : Over (Spec R)) (u : U.left),
  ∃ (B : CommRingCat.{0}) (s : R ⟶ B) (ι : Spec B ⟶ U.left) (_ : IsOpenImmersion ι) (b : Spec B),
    ι ≫ U.hom = Spec.map s ∧ ι b = u
def CokAff : Prop := A2 → DivisorNaturality → B1 → ∀ (q : ℕ) [NeZero q] {X : Scheme.{0}} {R : CommRingCat.{0}} (p : X ⟶ Spec R)
  [QuasiCompact p] [IsSeparated p], IsUnit (q : R) →
  ∀ (i : ℤ) (r : ℕ → ℕ) (c : ∀ a : ℕ, Fin (r a) → Ht q (sch.obj X) a i) (M N : ℕ) (n : ℤ),
  (∀ (A : CommRingCat.{0}) (s : R ⟶ A), SH A → IsoUpTo N (lh q p (Spec.map s) i r c M n)) →
  ∀ (B : CommRingCat.{0}) (s : R ⟶ B) (b : Spec B) (x : Ht q (sch.obj (pullback p (Spec.map s))) n i),
  ∃ (C : CommRingCat.{0}) (t : B ⟶ C), t.hom.Etale ∧ (∃ w : Spec C, Spec.map t w = b) ∧
    ∃ y, lh q p (Spec.map (s ≫ t)) i r c M n y = N • pull _ (sch.map (bcMap p s (s ≫ t) t rfl)) _ _ x
end LateralTheory.KummerTheory.LHCut


