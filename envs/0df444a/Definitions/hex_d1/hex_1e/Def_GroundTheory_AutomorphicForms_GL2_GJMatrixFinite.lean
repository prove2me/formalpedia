-- Prove2me | Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
-- name    : GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T10:41:30.73855+00:00
-- url     : https://prove2.me/theorems/d11e9a83-2bdf-49ec-a3e4-ea506164977b
-- title:
--   GJMatrix Finite
-- statement:
--   Definitions and structural lemmas for GJMatrix Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixFinite.lean

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField IsDedekindDomain MeasureTheory Measure Filter Topology
open scoped NumberField.AdeleRing nonZeroDivisors Pointwise
noncomputable section
section Generic
variable {X : Type*} [AddCommGroup X]
def cosetInd (H : AddSubgroup X) (a : X) : X → ℂ :=
  fun x ↦ by classical exact if x - a ∈ H then 1 else 0
variable [TopologicalSpace X] [IsTopologicalAddGroup X] {𝓗 : Set (AddSubgroup X)}
end Generic
variable (K : Type*) [Field K] [NumberField K] {ι : Type*} [Fintype ι]
def finiteSchwartzBruhatPi : Submodule ℂ ((ι → 𝔸ᶠ[K]) → ℂ) where
  carrier := {f | IsLocallyConstant f ∧ HasCompactSupport f}
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c _ hf := ⟨hf.1.comp (c • ·), hf.2.comp_left (smul_zero c)⟩
def finiteMeasurePi : Measure (ι → 𝔸ᶠ[K]) :=
  Measure.pi fun _ ↦ finiteAdeleMeasure K
instance : (finiteMeasurePi K (ι := ι)).IsAddHaarMeasure := by
  unfold finiteMeasurePi
  infer_instance
def finiteFourierPi (f : (ι → 𝔸ᶠ[K]) → ℂ) (y : ι → 𝔸ᶠ[K]) : ℂ :=
  ∫ x, f x * (finiteAdelicChar K (∑ i, x i * y i) : ℂ) ∂finiteMeasurePi K
variable {K}
def finiteTensor (g : ι → 𝔸ᶠ[K] → ℂ) : (ι → 𝔸ᶠ[K]) → ℂ :=
  fun x ↦ ∏ i, g i (x i)
end
end GroundTheory.Automorphic.GJMatrix


