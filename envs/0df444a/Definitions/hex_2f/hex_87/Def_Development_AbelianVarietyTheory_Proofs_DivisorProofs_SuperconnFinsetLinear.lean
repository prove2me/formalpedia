-- Prove2me | Definitions.hex_2f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFinsetLinear
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFinsetLinear
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:19:30.906744+00:00
-- url     : https://prove2.me/theorems/2f875521-5b67-43e5-bfbb-f4108b40e22f
-- title:
--   Superconn Finset Linear
-- statement:
--   Definitions and structural lemmas for Superconn Finset Linear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnFinsetLinear.lean

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SuperconnLinear
section Alg
variable {m : ℕ}
end Alg
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
  (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E)
variable {F G : Pt E g → Ext (n + n + g)} {P : Pt E g}
end GlobalTheory.SuperconnLinear


