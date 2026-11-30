-- Prove2me | Definitions.hex_ea.hex_91.Def_Development_EtaleCohomology_EtaleTrace_TorsionH0PointAndSections
-- name    : Development_EtaleCohomology_EtaleTrace_TorsionH0PointAndSections
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:21:48.26455+00:00
-- url     : https://prove2.me/theorems/ea919d62-9b4d-5bbe-926f-9d4dbb312b09
-- title:
--   Torsion H0 Point And Sections
-- statement:
--   Definitions and structural lemmas for Torsion H0 Point And Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TorsionH0PointAndSections.lean

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
namespace LateralTheory.EtaleTrace
def TorsionH0PointAndSections : Prop := Base → ∀ (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [IsAlgClosed k], (l : k) ≠ 0 → ∀ j : ℕ,
  ((∀ z : Ht (l ^ j) (sch.obj (S k)) 0 0, ∃ a : ℕ, z = a • one (l ^ j) (sch.obj (S k))) ∧
    ∀ a : ℕ, a • one (l ^ j) (sch.obj (S k)) = 0 → l ^ j ∣ a) ∧
  ∀ {X : Scheme.{0}} (p : X ⟶ S k), IsProper p → ∀ z : Ht (l ^ j) (sch.obj X) 0 0,
    ((∀ y : Pt p, pull (ZMod (l ^ j)) (sch.map y.1) (tw (l ^ j) 0) 0 z = 0) → z = 0) ∧
    (ConnectedSpace X → ∀ y y' : Pt p,
      pull (ZMod (l ^ j)) (sch.map y.1) (tw (l ^ j) 0) 0 z = pull (ZMod (l ^ j)) (sch.map y'.1) (tw (l ^ j) 0) 0 z)
def LadicH0FromTorsion : Prop := LRing → TorsionH0PointAndSections → LadicH0LocallyConstant
end LateralTheory.EtaleTrace


