-- Prove2me | Definitions.hex_19.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrepDiscreteSeriesSum
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrepDiscreteSeriesSum
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T05:00:44.085558+00:00
-- url     : https://prove2.me/theorems/19f12746-4398-5a92-86c6-f566698c2f15
-- title:
--   Frep Discrete Series Sum
-- statement:
--   Definitions and structural lemmas for Frep Discrete Series Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrepDiscreteSeriesSum.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.TensAdj
section
variable {k r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {ρ : Mx k r → Matrix ι ι ℂ} {Γ : Matrix ι ι ℂ} {R : Rep k r} {RI : κ → Rep k r}
  {io : ∀ I, ι → (RI I).H → R.H} {pr : ∀ I, ι → R.H → (RI I).H} {ep : κ → ℝ}
end
end GlobalTheory.TensAdj


