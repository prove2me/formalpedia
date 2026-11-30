-- Prove2me | Definitions.hex_26.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupMeas
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupMeas
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T12:08:51.459367+00:00
-- url     : https://prove2.me/theorems/26786f9b-0c3a-5f69-85d3-1629f8696b5b
-- title:
--   Sup Meas
-- statement:
--   Definitions and structural lemmas for Sup Meas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupMeas.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
namespace GlobalTheory.SupMeas
noncomputable def supMeas {G : Type} [Group G] [MeasurableSpace G] (N Q : Subgroup G) (νN : Measure N) :
    Measure ↥(Q ⊔ N) :=
  Measure.sum fun k : ↥(Q ⊔ N) ⧸ N.subgroupOf (Q ⊔ N) =>
    νN.map fun n => Subgroup.inclusion (le_sup_right : N ≤ Q ⊔ N) n * Quotient.out k
end GlobalTheory.SupMeas


