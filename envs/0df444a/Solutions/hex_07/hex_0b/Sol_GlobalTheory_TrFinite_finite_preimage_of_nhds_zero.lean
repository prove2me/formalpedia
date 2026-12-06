-- Prove2me | solution 1 for GlobalTheory.TrFinite.finite_preimage_of_nhds_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:40:26.536491+00:00
-- url     : https://prove2.me/submissions/70f51c61-fc0f-4f24-9ce6-94cb541b0a3d

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_30.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DiscreteTopologyRationalPointsHermitianSpace
import Definitions.hex_49.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePreimageOfNhdsZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.TrFinite
theorem solution {A G : Type} [AddCommGroup A] [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (f : A →+ G) {U : Set G} (hU : U ∈ 𝓝 (0 : G)) (h : ∀ x, f x ∈ U → x = 0)
    {K : Set G} (hK : IsCompact K) : {x | f x ∈ K}.Finite := by
  obtain ⟨V, hV0, hV⟩ : ∃ V ∈ 𝓝 (0 : G), ∀ a ∈ V, ∀ b ∈ V, a - b ∈ U := by
    have ht : Tendsto (fun p : G × G => p.1 - p.2) (𝓝 ((0 : G), (0 : G))) (𝓝 0) := by
      simpa using (continuous_sub.tendsto ((0 : G), (0 : G)))
    have h2 := ht hU
    rw [nhds_prod_eq] at h2
    obtain ⟨V1, h1, V2, h2', hs⟩ := Filter.mem_prod_iff.1 h2
    exact ⟨V1 ∩ V2, inter_mem h1 h2', fun a ha b hb => @hs (a, b) ⟨ha.1, hb.2⟩⟩
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun k => (fun y => y - k) ⁻¹' V) (fun k _ => by
    have hc : Continuous fun y : G => y - k := continuous_id.sub continuous_const
    exact hc.continuousAt.preimage_mem_nhds (by simpa using hV0))
  have hsub : {x | f x ∈ K} ⊆ ⋃ k ∈ t, {x | f x - k ∈ V} := fun x hx => by
    have := ht hx
    simp only [Set.mem_iUnion, Set.mem_preimage] at this ⊢
    exact this
  refine Set.Finite.subset (Set.Finite.biUnion t.finite_toSet fun k _ => ?_) hsub
  refine Set.Subsingleton.finite fun x hx y hy => ?_
  have hm : f (x - y) ∈ U := by
    have := hV _ hx _ hy
    rwa [sub_sub_sub_cancel_right, ← map_sub] at this
  exact sub_eq_zero.1 (h _ hm)
