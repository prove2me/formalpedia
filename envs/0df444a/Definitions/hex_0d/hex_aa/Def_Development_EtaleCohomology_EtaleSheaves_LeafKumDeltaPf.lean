-- Prove2me | Definitions.hex_0d.hex_aa.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumDeltaPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafKumDeltaPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:38:06.855945+00:00
-- url     : https://prove2.me/theorems/0daa4f75-5443-58db-ab3d-ffc85f1085cd
-- title:
--   Leaf Kum Delta Pf
-- statement:
--   Definitions and structural lemmas for Leaf Kum Delta Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafKumDeltaPf.lean

import Definitions.hex_59.hex_33.Def_Development_EtaleCohomology_EtaleSheaves_LeafKillCut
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
namespace LateralTheory.E.LeafKumDeltaPf
open LateralTheory.E.E4
def LeafKumSeq : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (Ω : Type) [Field Ω] [IsAlgClosed Ω], IsUnit (q : Ω) →
  ∀ {C : Scheme.{0}} (c : C ⟶ Sp Ω), IsCurve c →
  ∃ (δ : H ℤ (sch.obj C) Gm 1 →+ Ht q (sch.obj C) 2 1) (ι : Ht q (sch.obj C) 2 1 →+ H ℤ (sch.obj C) Gm 2),
    (∀ y, δ y = 0 ↔ ∃ z, y = q • z) ∧ ∀ x, ι x = 0 ↔ ∃ y, δ y = x
def LeafBrCurve : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (Ω : Type) [Field Ω] [IsAlgClosed Ω], IsUnit (q : Ω) →
  ∀ {C : Scheme.{0}} (c : C ⟶ Sp Ω), IsCurve c → ∀ w : H ℤ (sch.obj C) Gm 2, q • w = 0 → w = 0
end LateralTheory.E.LeafKumDeltaPf
end


