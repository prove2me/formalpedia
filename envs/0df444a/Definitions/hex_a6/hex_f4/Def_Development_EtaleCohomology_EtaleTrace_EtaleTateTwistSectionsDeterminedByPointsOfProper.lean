-- Prove2me | Definitions.hex_a6.hex_f4.Def_Development_EtaleCohomology_EtaleTrace_EtaleTateTwistSectionsDeterminedByPointsOfProper
-- name    : Development_EtaleCohomology_EtaleTrace_EtaleTateTwistSectionsDeterminedByPointsOfProper
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:27:44.301884+00:00
-- url     : https://prove2.me/theorems/a6f4e1f0-b536-5f6d-b208-e6a62b58d95e
-- title:
--   Etale Tate Twist Sections Determined By Points Of Proper
-- statement:
--   Definitions and structural lemmas for Etale Tate Twist Sections Determined By Points Of Proper, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/EtaleTateTwistSectionsDeterminedByPointsOfProper.lean

import Definitions.hex_ea.hex_91.Def_Development_EtaleCohomology_EtaleTrace_TorsionH0PointAndSections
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
def TorsionH0PointGenerated : Prop := Base → ∀ (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [IsAlgClosed k], (l : k) ≠ 0 → ∀ j : ℕ,
  (∀ z : Ht (l ^ j) (sch.obj (S k)) 0 0, ∃ a : ℕ, z = a • one (l ^ j) (sch.obj (S k))) ∧
    ∀ a : ℕ, a • one (l ^ j) (sch.obj (S k)) = 0 → l ^ j ∣ a
def EtaleTateTwistSectionsDeterminedByPointsOfProper : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [IsAlgClosed k], (l : k) ≠ 0 → ∀ j : ℕ,
  ∀ {X : Scheme.{0}} (p : X ⟶ S k), IsProper p → ∀ s : Sec (tw (l ^ j) 0) X,
    ((∀ y : Pt p, Sec.res y.1 s = 0) → s = 0) ∧
    (ConnectedSpace X → ∀ y y' : Pt p, Sec.res y.1 s = Sec.res y'.1 s)
end LateralTheory.EtaleTrace


