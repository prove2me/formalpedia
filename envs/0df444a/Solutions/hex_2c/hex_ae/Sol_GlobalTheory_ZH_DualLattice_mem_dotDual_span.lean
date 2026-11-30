-- Prove2me | solution 1 for GlobalTheory.ZH.DualLattice.mem_dotDual_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:55:26.802395+00:00
-- url     : https://prove2.me/submissions/49e86580-bd71-42e7-bca7-eb0c315c2f16

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix
noncomputable section
namespace GlobalTheory.ZH.DualLattice
section Algebra
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : Subalgebra o Ω) {J : Type} [Fintype J]
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry in
open scoped CategoryTheory.Obj in
open Classical in
open Matrix in
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : Subalgebra o Ω) {J : Type}
  [Fintype J] in
private theorem mem_dotDual_iff' (N : Submodule S (J → Ω)) (v : J → Ω) :
    v ∈ _root_.GlobalTheory.ZH.DualLattice.dotDual S N ↔ ∀ w ∈ N, w ⬝ᵥ v ∈ S :=
  Iff.rfl
variable [DecidableEq J]
end Algebra
end GlobalTheory.ZH.DualLattice
end
end

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.DualLattice
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : Subalgebra o Ω) {J : Type} [Fintype J]
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open Classical
open Matrix
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : Subalgebra o Ω) {J : Type}
  [Fintype J]
namespace GlobalTheory.ZH.DualLattice
namespace _root_.GlobalTheory.ZH.DualLattice
theorem _root_.solution {I : Type} (a : I → J → Ω) (v : J → Ω) :
    v ∈ _root_.GlobalTheory.ZH.DualLattice.dotDual S (Submodule.span S (Set.range a)) ↔ ∀ i, a i ⬝ᵥ v ∈ S := by
  rw [mem_dotDual_iff']
  constructor
  · intro h i
    exact h _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact h i
    | zero =>
      rw [zero_dotProduct]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [add_dotProduct]
      exact add_mem hx hy
    | smul c x _ hx =>
      rw [smul_dotProduct, Subalgebra.smul_def, smul_eq_mul]
      exact mul_mem c.2 hx
end _root_.GlobalTheory.ZH.DualLattice
end GlobalTheory.ZH.DualLattice
