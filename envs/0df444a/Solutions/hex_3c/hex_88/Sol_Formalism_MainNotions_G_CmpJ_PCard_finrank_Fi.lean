-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PCard.finrank_Fi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:40:56.893736+00:00
-- url     : https://prove2.me/submissions/c83f4f1c-f754-4790-9573-e96015be9d3d

import Definitions.hex_f5.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison
import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
import Theorems.hex_56.hex_25.Thm_Formalism_MainNotions_G_CmpJ_PCard_fin_fac
import Theorems.hex_c8.hex_14.Thm_Formalism_MainNotions_G_CmpJ_PCard_fin_Fi
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCard
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms NumberField Module
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}
namespace Formalism.MainNotions.G.CmpJ.PCard
theorem _root_.solution (S : StepIn M i hi G) : finrank ℂ (M.Fi i) = ∑ β ∈ chs S, finrank ℂ (FiB S β) := by
  classical
  have := fin_Fi M i
  have : Module.Finite ℂ ((β : chs S) → FiB S β.1) := Module.Finite.equiv (eF S)
  have : ∀ β : chs S, Module.Finite ℂ (FiB S β.1) := fun β => fin_fac (R := ℂ) (φ := fun β : chs S => FiB S β.1) β
  rw [(eF S).finrank_eq, Module.finrank_pi_fintype, Finset.sum_coe_sort (chs S) fun β => finrank ℂ (FiB S β)]
end Formalism.MainNotions.G.CmpJ.PCard
