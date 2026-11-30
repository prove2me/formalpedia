-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.coordCount_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:48:40.012408+00:00
-- url     : https://prove2.me/submissions/a4dcbf6d-cb1b-47ac-9fc4-c20c6d8ea9de

import Definitions.hex_c1.hex_36.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordH
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_95.hex_a1.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_coordCount_of
import Theorems.hex_c3.hex_92.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_one_le_radius_sq
import Theorems.hex_61.hex_6a.Thm_Formalism_MainNotions_flipTwoThree_b_finrank_host
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree Cc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (D : D7) (u : D.what₂.Word) (C₀ : ℝ) (hC : 1 ≤ C₀) (S : HSpace D.host.E) (q n : ℕ)
    (hn : 1 ≤ n) (hr : S.rank = n) (hF : GramFac S) :
    CoordCount S q (msRho D u C₀ n) (coordinateLogBound D u C₀ n) := by
  have h1 := one_le_radius_sq D u C₀ hC n hn
  have hl := Real.log_nonneg h1
  refine coordCount_of S q _ _ (by unfold msRho; linarith) hF ?_
  rw [hr, Formalism.MainNotions.flipTwoThree.b_finrank_host]
  have hpos : 0 < msRho D u C₀ n ^ (2 * D.R.f * n * n) := pow_pos (by unfold msRho; linarith) _
  rw [← Real.log_le_iff_le_exp hpos, Real.log_pow]
  unfold msRho coordinateLogBound
  push_cast
  have hn' : (0 : ℝ) ≤ n := by positivity
  have hf : (0 : ℝ) ≤ D.R.f := by positivity
  have hp : 0 ≤ (D.R.f : ℝ) * n * Real.log (radiusSq D u C₀ n) := mul_nonneg (mul_nonneg hf hn') hl
  nlinarith [hp]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
