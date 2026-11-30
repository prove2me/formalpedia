-- Prove2me | Definitions.hex_5a.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_LocGlueEtPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LocGlueEtPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:49:21.028743+00:00
-- url     : https://prove2.me/theorems/5af72bf2-23ab-536c-b80f-ed3c6c42111f
-- title:
--   Loc Glue Et Pf
-- statement:
--   Definitions and structural lemmas for Loc Glue Et Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocGlueEtPf.lean

import Definitions.hex_1b.hex_8a.Def_Development_EtaleCohomology_EtaleSheaves_LocSurjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.LeafLocStalkPf LateralTheory.E.LocSurjPf
namespace LateralTheory.E.LocGlueEtPf
def StalkBC : Prop := Hyps → ∀ (q : ℕ) [NeZero q] {Y X W : Scheme.{0}} (f : Y ⟶ X) (w : W ⟶ X), Etale w → ∀ i : ℤ,
  StalkH q f i → StalkH q (pullback.snd f w) i
def GlueRel : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (n : ℤ) (i : ℤ) {Y X : Scheme.{0}} (f : Y ⟶ X),
  (∀ (W : Scheme.{0}) (w : W ⟶ X), Etale w → ∀ m' < n, RelZS (ZMod q) (tw q i) m' (cechAug (pullback.snd f w))) →
    ∀ m : ℤ, m + 1 = n → ∀ y : Ht q (cech f) m i, EtLift q f i m y →
      y ∈ Set.range (pull (ZMod q) (cechAug f) (tw q i) m)
end LateralTheory.E.LocGlueEtPf


