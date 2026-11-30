-- Prove2me | Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T10:34:29.892495+00:00
-- url     : https://prove2.me/theorems/eb4094fd-1f37-5608-bf49-f9466dec0724
-- title:
--   Span Eq Span Minor
-- statement:
--   Definitions and structural lemmas for Span Eq Span Minor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SpanEqSpanMinor.lean

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix
noncomputable section
namespace GlobalTheory.ZH.DualLattice
section Algebra
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : Subalgebra o Ω) {J : Type} [Fintype J]
def dotDual (N : Submodule S (J → Ω)) : Submodule S (J → Ω) where
  carrier := {v | ∀ w ∈ N, w ⬝ᵥ v ∈ S}
  add_mem' ha hb w hw := by
    rw [dotProduct_add]
    exact add_mem (ha w hw) (hb w hw)
  zero_mem' w _ := by
    rw [dotProduct_zero]
    exact zero_mem _
  smul_mem' c v hv w hw := by
    rw [dotProduct_smul, Subalgebra.smul_def, smul_eq_mul]
    exact mul_mem c.2 (hv w hw)
variable [DecidableEq J]
end Algebra
end GlobalTheory.ZH.DualLattice
end


