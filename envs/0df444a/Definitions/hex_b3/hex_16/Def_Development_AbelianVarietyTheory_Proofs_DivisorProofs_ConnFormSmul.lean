-- Prove2me | Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:33:12.743863+00:00
-- url     : https://prove2.me/theorems/b316cbb7-06ec-44de-af15-273a6945b9f7
-- title:
--   Conn Form Smul
-- statement:
--   Definitions and structural lemmas for Conn Form Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnFormSmul.lean

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
namespace GlobalTheory.TorsionForm.Gauge
open GlobalTheory.TorsionForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
def commOp (τ : E → Matrix (Fin g) (Fin g) ℂ) (β : Fin n → E) (u : ℝ) (ρ : Pt E g → ℂ)
    (P : Pt E g) (w : Ext (n + n + g)) : Ext (n + n + g) :=
  ∑ i, (d10 ρ P (hor τ P (β i)) • wedge (dt g i) w + d01 ρ P (hor τ P (β i)) • wedge (dtb g i) w) +
    (Real.sqrt u : ℂ) • (∑ a, d01 ρ P (vert E a) • wedge (dzb n a) w -
      ∑ a, ∑ c, (2 * imPart τ P.1 a c * d10 ρ P (vert E a)) • contr (dzb n c) w)
end GlobalTheory.TorsionForm.Gauge


