-- Prove2me | solution 1 for GlobalTheory.Mean4O.isBd_of_isBdSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:12:35.177654+00:00
-- url     : https://prove2.me/submissions/b9735cfc-e647-4826-8d9d-b668cc9bbac9

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_31.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableOnOfNormLeSumAbsLogAddLogLog
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
import Theorems.hex_7f.hex_b1.Thm_GlobalTheory_Mean4O_BdSec_interior_bdry
import Theorems.hex_ab.hex_ab.Thm_GlobalTheory_Mean4O_BdSec_bdry_null_chart
import Theorems.hex_9b.hex_b4.Thm_GlobalTheory_Mean4O_BdSec_toBot
import Theorems.hex_57.hex_1d.Thm_GlobalTheory_Mean4O_BdSec_smoothOn
import Theorems.hex_89.hex_92.Thm_GlobalTheory_Mean4O_BdSec_mIntegrable
import Theorems.hex_18.hex_a6.Thm_GlobalTheory_Mean4O_BdSec_exists_pshOff
import Theorems.hex_2c.hex_68.Thm_GlobalTheory_Mean4O_IsBdSec_exp_le
import Theorems.hex_5c.hex_21.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_isClosed_bdry


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O
open ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
namespace GlobalTheory.Mean4O
theorem _root_.solution (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [ConnectedSpace X]
    (A : FinHolAtlas e X) (Z : Set X) (r : X → ℝ) (Om L : LocPot X) (s : X → X → ℂ)
    (hO : IsPotential A Om) (hP : IsPosPot A Om) (h : IsBdSec A Z r L s) : IsBd A Z r Om := by
  have he := IsBdSec.exp_le A Z r h
  obtain ⟨hL, hS, -, rfl, hne, hr⟩ := h
  have hi := BdSec.interior_bdry hS hne
  exact ⟨isClosed_bdry hS, BdSec.bdry_null_chart hS hi, hO, hP, BdSec.smoothOn hL hS hr, he, BdSec.toBot hL hS hr,
    BdSec.mIntegrable hL hS hr hi fun _ => hO, BdSec.exists_pshOff hO hP hL hS hr⟩
end GlobalTheory.Mean4O
