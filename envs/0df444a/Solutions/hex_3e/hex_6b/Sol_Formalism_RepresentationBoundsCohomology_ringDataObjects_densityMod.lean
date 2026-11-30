-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.ringDataObjects.densityMod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:01:29.328193+00:00
-- url     : https://prove2.me/submissions/fb8e0622-ca8d-4625-ae71-56c312cb1a5a

import Definitions.hex_84.hex_e8.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_Statement
import Definitions.hex_9e.hex_d8.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_Density

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities
namespace Formalism.RepresentationBoundsCohomology.ringDataObjects
theorem _root_.solution (k A : Type*) [Field k] [Ring A] [Algebra k A] {ι : Type*} [Fintype ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module A (V i)]
    [∀ i, IsScalarTower k A (V i)] [∀ i, FiniteDimensional k (V i)]
    (hS : ∀ i, IsSemisimpleModule A (V i))
    (hsc : ∀ i, ∀ φ : V i →ₗ[A] V i, ∃ c : k, ∀ v, φ v = c • v)
    (hz : ∀ i j, i ≠ j → ∀ φ : V j →ₗ[A] V i, φ = 0)
    (f : ∀ i, V i →ₗ[k] V i) : ∃ a : A, ∀ i v, a • v = f i v := by
  have hφ : ∀ φ : Module.End A (∀ i, V i), ∃ c : ι → k, ∀ w i, φ w i = c i • w i := by
    intro φ
    choose c hc using fun i => hsc i ((LinearMap.proj i).comp (φ.comp (LinearMap.single A V i)))
    refine ⟨c, fun w i => ?_⟩
    have hw : w = ∑ j, Pi.single j (w j) := (Finset.univ_sum_single w).symm
    conv_lhs => rw [hw]
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · exact hc i (w i)
    · intro j _ hj
      have := LinearMap.congr_fun
        (hz i j (Ne.symm hj) ((LinearMap.proj i).comp (φ.comp (LinearMap.single A V j)))) (w j)
      exact this
    · intro h; exact absurd (Finset.mem_univ i) h
  let F : Module.End (Module.End A (∀ i, V i)) (∀ i, V i) :=
    { toFun := fun w i => f i (w i)
      map_add' := fun w w' => by funext i; simp
      map_smul' := fun φ w => by
        obtain ⟨c, hc⟩ := hφ φ
        funext i
        simp only [Module.End.smul_def, RingHom.id_apply, hc, (f i).map_smul] }
  obtain ⟨a, ha⟩ := jacobson_density F (Finset.univ.image (Module.finBasis k (∀ i, V i)))
  let F' : (∀ i, V i) →ₗ[k] (∀ i, V i) := LinearMap.pi fun i => (f i).comp (LinearMap.proj i)
  have hEq : DistribSMul.toLinearMap k (∀ i, V i) a = F' := by
    refine (Module.finBasis k (∀ i, V i)).ext fun b => ?_
    have := ha (Module.finBasis k (∀ i, V i) b) (Finset.mem_image_of_mem _ (Finset.mem_univ b))
    exact this.symm
  refine ⟨a, fun i v => ?_⟩
  have := congrFun (LinearMap.congr_fun hEq (Pi.single i v)) i
  simpa [F'] using this
end Formalism.RepresentationBoundsCohomology.ringDataObjects
