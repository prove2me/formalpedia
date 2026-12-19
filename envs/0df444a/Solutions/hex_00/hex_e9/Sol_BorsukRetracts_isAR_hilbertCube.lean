-- Prove2me | solution 1 for BorsukRetracts.isAR_hilbertCube
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-19T03:27:17.315668+00:00
-- url     : https://prove2.me/submissions/cafa9c4f-618d-4a87-b305-8a6a4e133957

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Definitions.hex_26.hex_a8.Def_BorsukPhase2Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
namespace BorsukRetracts
theorem _root_.solution : IsAR ClassMetrizable.{0} HilbertCube := by
  constructor
  · exact ⟨inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (ℕ → Set.Icc (0 : ℝ) 1)),
      inferInstanceAs (T2Space (ℕ → Set.Icc (0 : ℝ) 1))⟩
  · intro X _ hX e he
    have : TopologicalSpace.PseudoMetrizableSpace X := hX.1
    have : T2Space X := hX.2
    let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
    have hcl : IsClosed (Set.range e) := he.isClosed_range
    let eHomeo : HilbertCube ≃ₜ Set.range e := he.isEmbedding.toHomeomorph
    let inv : C(Set.range e, HilbertCube) := ⟨eHomeo.symm, eHomeo.symm.continuous⟩
    have hex : ∀ n : ℕ, ∃ F : C(X, Set.Icc (0 : ℝ) 1),
        ∀ a : Set.range e, F a.1 = inv a n := by
      intro n
      let fn : C(Set.range e, ℝ) :=
        ⟨fun a => (inv a n : ℝ), continuous_subtype_val.comp ((continuous_apply n).comp inv.continuous)⟩
      obtain ⟨F₀, hF₀⟩ := fn.exists_restrict_eq hcl
      let F : C(X, Set.Icc (0 : ℝ) 1) :=
        ⟨fun x => Set.projIcc (0 : ℝ) 1 zero_le_one (F₀ x),
          continuous_projIcc.comp F₀.continuous⟩
      refine ⟨F, fun a => ?_⟩
      have hval : F₀ a.1 = (inv a n : ℝ) := by
        simpa [fn] using congrFun (congrArg DFunLike.coe hF₀) a
      change Set.projIcc (0 : ℝ) 1 zero_le_one (F₀ a.1) = inv a n
      rw [hval]
      exact Subtype.ext (by simp [Set.projIcc, (inv a n).2.1, (inv a n).2.2])
    choose F hF using hex
    let G : C(X, HilbertCube) := ⟨fun x n => F n x, continuous_pi fun n => (F n).continuous⟩
    let r : C(X, Set.range e) :=
      ⟨fun x => ⟨e (G x), ⟨G x, rfl⟩⟩, (he.continuous.comp G.continuous).subtype_mk _⟩
    refine ⟨r, fun a => ?_⟩
    apply Subtype.ext
    change e (G a.1) = a.1
    have hG : G a.1 = inv a := by
      funext n
      exact hF n a
    rw [hG]
    exact congrArg Subtype.val (eHomeo.apply_symm_apply a)
end BorsukRetracts
