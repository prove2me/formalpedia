-- Prove2me | Definitions.hex_fb.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_BasePointPsiExpFormula
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_BasePointPsiExpFormula
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T14:31:11.097238+00:00
-- url     : https://prove2.me/theorems/fbd5ac94-65fc-5e39-86da-79fb6348b78d
-- title:
--   Base Point Psi Exp Formula
-- statement:
--   Definitions and structural lemmas for Base Point Psi Exp Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/BasePointPsiExpFormula.lean

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_a4.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart
import Definitions.hex_d3.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_OneParameterSubgroups_ExistsCyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
open Matrix Formalism.QuantumDeterminants Finset
open scoped Matrix.Norms.Operator
variable {k r : ℕ}
def nxt (k r : ℕ) (a : Fin r) : Fin (2 * r + k + 1) :=
  if a.val + 1 < r then ⟨a.val + 1, by omega⟩ else ⟨r + k, by omega⟩
def emb (k : ℕ) (v : Fin (2 * r + 1) → ℝ) : Fin (2 * r + k + 1) → ℂ :=
  fun i => if h : k ≤ i.val then ((v ⟨i.val - k, by omega⟩ : ℝ) : ℂ) else 0
def formJ (k r : ℕ) (x y : Fin (2 * r + k + 1) → ℂ) : ℂ :=
  ∑ s, star (x s) * (if parEps k r s then 1 else -1) * y s
end ReciprocityTheory.ChartRestriction.DS.Lap.Base


