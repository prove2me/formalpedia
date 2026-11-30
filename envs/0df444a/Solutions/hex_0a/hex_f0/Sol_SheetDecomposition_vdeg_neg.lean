-- Prove2me | solution 1 for SheetDecomposition.vdeg_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:19:18.482448+00:00
-- url     : https://prove2.me/submissions/a7da9bda-bfb8-429c-9cea-dbf53ae6c144

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_e4.hex_36.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI.I4
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {K : Type} [Fintype K] {ι : K → Type} [∀ b, Fintype (ι b)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ b, Fintype (ι' b)] {K'' : Type} [Fintype K''] {ι'' : K'' → Type}
  [∀ b, Fintype (ι'' b)]
namespace SheetDecomposition
theorem _root_.solution (O : ValuationSubring Ω) (y : (Σ b, ι b) → Ω) (a : K → ℤ) : vdeg O y (-a) = (vdeg O y a)⁻¹ := by
  unfold vdeg
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun b _ => zpow_neg _ _
end SheetDecomposition
