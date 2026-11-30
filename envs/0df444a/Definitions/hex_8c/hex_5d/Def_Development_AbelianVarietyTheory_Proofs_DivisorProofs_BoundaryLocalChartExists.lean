-- Prove2me | Definitions.hex_8c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryLocalChartExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryLocalChartExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:48:45.796719+00:00
-- url     : https://prove2.me/theorems/8c5d380d-3289-4a60-bbc1-368d757db9f2
-- title:
--   Boundary Local Chart Exists
-- statement:
--   Definitions and structural lemmas for Boundary Local Chart Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryLocalChartExists.lean

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero


set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M Topology Metric
noncomputable section
namespace GlobalTheory.AdaptedChart
variable {D : ℕ} {Y : Type} [TopologicalSpace Y]
def aff (c : Fin D → ℂ) (δ : ℝ) (hδ : δ ≠ 0) : (Fin D → ℂ) ≃ₜ (Fin D → ℂ) :=
  (Homeomorph.subRight c).trans (Homeomorph.smulOfNeZero ((δ : ℂ)⁻¹) (by simpa using hδ))
def rescale (ψ : OpenPartialHomeomorph Y (Fin D → ℂ)) (c : Fin D → ℂ) (δ : ℝ) (hδ : δ ≠ 0) :
    OpenPartialHomeomorph Y (Fin D → ℂ) :=
  ((ψ.trans (aff c δ hδ).toOpenPartialHomeomorph).symm.restrOpen (ball 0 1) isOpen_ball).symm
end GlobalTheory.AdaptedChart


