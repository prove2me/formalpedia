-- Prove2me | Definitions.hex_a4.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_LeafSuppKillPfSec
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafSuppKillPfSec
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:38:16.979445+00:00
-- url     : https://prove2.me/theorems/a4a68fe5-588c-55ec-aa5d-580c8df29cc4
-- title:
--   Leaf Supp Kill Pf Sec
-- statement:
--   Definitions and structural lemmas for Leaf Supp Kill Pf Sec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSuppKillPfSec.lean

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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.E.E8
def LeafTwSecKill : Prop := ∀ (q : ℕ) [NeZero q] {X Z : Scheme.{0}} [IsNoetherian X] (ι : Z ⟶ X) [IsClosedImmersion ι],
  IsUnit (q : Γ(X, ⊤)) → ∀ (j : ℤ) (s : Sec (tw q j) X), Sec.res ι s = 0 →
  ∀ x ∈ Set.range ι, ∃ (W : Scheme.{0}) (w : W ⟶ X), Etale w ∧ x ∈ Set.range w ∧ Sec.res w s = 0
end LateralTheory.E.E8


