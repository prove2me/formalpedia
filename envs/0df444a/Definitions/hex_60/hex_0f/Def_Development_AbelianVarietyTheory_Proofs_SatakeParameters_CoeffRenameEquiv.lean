-- Prove2me | Definitions.hex_60.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffRenameEquiv
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffRenameEquiv
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:30:24.325393+00:00
-- url     : https://prove2.me/theorems/600f8de4-7cb8-519b-9f69-c653878798d5
-- title:
--   Coeff Rename Equiv
-- statement:
--   Definitions and structural lemmas for Coeff Rename Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CoeffRenameEquiv.lean

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_aa.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ShapeDegreeParity
import Definitions.hex_eb.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TeichmullerFactorisation
import Definitions.hex_d3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TauPlBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Classical
namespace GlobalTheory.InertCompare
section Series
variable {l : ℕ} [Fact l.Prime]
variable {d : ℕ} [NeZero d]
def twoCopies (d : ℕ) : ZMod d × Bool ≃ ZMod d ⊕ ZMod d where
  toFun x := if x.2 then Sum.inr x.1 else Sum.inl x.1
  invFun := Sum.elim (fun s => (s, false)) (fun s => (s, true))
  left_inv := by rintro ⟨s, _ | _⟩ <;> rfl
  right_inv := by rintro (s | s) <;> rfl
end Series
section Product
variable (D : D7) (l : ℕ) [Fact l.Prime]
end Product
end GlobalTheory.InertCompare


