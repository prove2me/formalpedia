-- Prove2me | Definitions.hex_4d.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_CasimirCommutation_CommCasimirCasimirK
-- name    : Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_CasimirCommutation_CommCasimirCasimirK
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:20:55.592816+00:00
-- url     : https://prove2.me/theorems/4d4dc6fc-fa4d-5c60-a0c6-a054526b57c6
-- title:
--   Comm Casimir Casimir K
-- statement:
--   Definitions and structural lemmas for Comm Casimir Casimir K, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/CasimirCommutation/CommCasimirCasimirK.lean

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Module.End
open scoped InnerProductSpace
namespace PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
namespace CompactOperatorsAlt
variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
def Lop (E : Fin n → Fin n → Module.End ℂ M) (μ : Fin n → ℝ) (a b : Fin n) : Module.End ℂ M :=
  E a b - (if a = b then (μ a : ℂ) else 0) • (1 : Module.End ℂ M)
def Bq (E : Fin n → Fin n → Module.End ℂ M) (μ : Fin n → ℝ) (y z : M) : ℂ :=
  ∑ a, ∑ b, ⟪Lop E μ a b y, Lop E μ a b z⟫_ℂ
def Qop (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (μ : Fin n → ℝ) : Module.End ℂ M :=
  ∑ a, ∑ b, (adjSign ε a b • E b a - (if a = b then (μ a : ℂ) else 0) • (1 : Module.End ℂ M)) * Lop E μ a b
def Aop (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) : Option (Fin n) → Module.End ℂ M
  | none => casimirK ε E
  | some c => E c c
end CompactOperatorsAlt
end PositivityTheory.RgHe3


