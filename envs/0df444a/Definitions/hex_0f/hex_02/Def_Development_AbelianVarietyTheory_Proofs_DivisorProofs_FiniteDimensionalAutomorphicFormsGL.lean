-- Prove2me | Definitions.hex_0f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalAutomorphicFormsGL
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalAutomorphicFormsGL
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T13:33:40.091909+00:00
-- url     : https://prove2.me/theorems/0f020c41-59e1-5d5d-91a4-6f43a36015b3
-- title:
--   Finite Dimensional Automorphic Forms GL
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Automorphic Forms GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalAutomorphicFormsGL.lean

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_cc.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFormsGlOfOpenLevelStatement
import Definitions.hex_80.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFormsGlOfOpenLevelInductionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
noncomputable section
namespace GlobalTheory.LeviCT
def slices {M₁ M₂ : Type} (V₁ : Submodule ℂ (M₁ → ℂ)) (V₂ : Submodule ℂ (M₂ → ℂ)) : Submodule ℂ (M₁ × M₂ → ℂ) where
  carrier := {F | (∀ m₂, (fun m₁ => F (m₁, m₂)) ∈ V₁) ∧ ∀ m₁, (fun m₂ => F (m₁, m₂)) ∈ V₂}
  add_mem' ha hb := ⟨fun m₂ => V₁.add_mem (ha.1 m₂) (hb.1 m₂), fun m₁ => V₂.add_mem (ha.2 m₁) (hb.2 m₁)⟩
  zero_mem' := ⟨fun _ => V₁.zero_mem, fun _ => V₂.zero_mem⟩
  smul_mem' c _ hF := ⟨fun m₂ => V₁.smul_mem c (hF.1 m₂), fun m₁ => V₂.smul_mem c (hF.2 m₁)⟩
end GlobalTheory.LeviCT


