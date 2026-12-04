-- Prove2me | Definitions.hex_12.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AmpUnifPOf
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AmpUnifPOf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T21:03:15.116302+00:00
-- url     : https://prove2.me/theorems/12c24dff-0c1d-5b47-8d85-5d4099c72da7
-- title:
--   Amp Unif POf
-- statement:
--   Definitions and structural lemmas for Amp Unif POf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/AmpUnifPOf.lean

import Mathlib
import Definitions.hex_18.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BDataOf
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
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
open Formalism.BasicNotions Formalism.MainNotions.S
namespace GlobalTheory.DiagB
def AmpUnifP : Prop :=
  ∀ Cg cb Cu cT CT C0 C1 : ℝ, ∃ Ca : ℝ, 0 ≤ Ca ∧ ∃ C'₀ Cl₀ : ℝ, ∀ C' Cl : ℝ, C'₀ ≤ C' → Cl₀ ≤ Cl →
    ∀ (D : D7) (large₂ : SizeData₂ D), Formalism.BasicNotions.Ties D → Formalism.MainNotions.S.Bridge.AmpIsBessel D large₂ C' Cl Cg cb Cu cT CT C0 0 C1 Ca
end GlobalTheory.DiagB


