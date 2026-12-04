-- Prove2me | Definitions.hex_80.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_DiagSmall
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_DiagSmall
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:10:15.448264+00:00
-- url     : https://prove2.me/theorems/809d0a48-45fa-539d-b28f-b84714df128f
-- title:
--   Diag Small
-- statement:
--   Definitions and structural lemmas for Diag Small, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/DiagSmall.lean

import Mathlib
import Definitions.hex_05.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_GammaRangeOfSizeHypotheses
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.RowsConc
namespace GlobalTheory.Core.Diag
def DiagSmall : Prop :=
  ∀ δ Cg cb Cu cT CT C0 : ℝ, 0 < δ → 0 < cb → 0 < cT → 1 ≤ C0 → ∃ CG₀ : ℝ, ∀ CG : ℝ, CG₀ ≤ CG →
    ∃ thr : ℝ, ∀ C' Cl : ℝ, thr ≤ C' → thr ≤ Cl →
    ∀ (D : D7) (L : ℝ), TrueS D → TFrameAt D → HasLed D L CG → GlobalTheory.Core.Deg.HypL D L C' Cl Cg cb Cu cT CT → StandingNumericalData D C0 →
      ∀ u, GlobalTheory.Core.Rk.DiagS D u δ
end GlobalTheory.Core.Diag


