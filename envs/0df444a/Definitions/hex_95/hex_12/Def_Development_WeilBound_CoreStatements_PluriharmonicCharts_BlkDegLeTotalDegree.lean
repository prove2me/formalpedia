-- Prove2me | Definitions.hex_95.hex_12.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_BlkDegLeTotalDegree
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_BlkDegLeTotalDegree
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:08:50.366073+00:00
-- url     : https://prove2.me/theorems/9512623b-72bb-444e-b84d-d6bf38b615a8
-- title:
--   Blk Deg Le Total Degree
-- statement:
--   Definitions and structural lemmas for Blk Deg Le Total Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/BlkDegLeTotalDegree.lean

import Mathlib
import Definitions.hex_a7.hex_68.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_MemConePtsIffChartIdeal
import Definitions.hex_d0.hex_2b.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LocTransfer
import Definitions.hex_da.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_IsIntersectionFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PositivityTheory.Xgp.c_bm_exists_boundary
open MvPolynomial Classical
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
def blkDeg (m : (Σ k, ι k) →₀ ℕ) (k : K) : ℕ := ∑ i, m ⟨k, i⟩
def padExp (p : (k : K) → ι k) (T : ℕ) (m : (Σ k, ι k) →₀ ℕ) : (Σ k, ι k) →₀ ℕ :=
  ∑ k, Finsupp.single ⟨k, p k⟩ (T - blkDeg m k)
end
end PositivityTheory.Xgp.c_bm_exists_boundary


