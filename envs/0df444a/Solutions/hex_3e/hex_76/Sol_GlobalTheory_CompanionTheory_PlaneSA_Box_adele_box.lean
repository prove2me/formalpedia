-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.Box.adele_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:04:14.721132+00:00
-- url     : https://prove2.me/submissions/30c9ae38-04ed-4a13-9741-25acbe453156

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_6e.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionNeighbourhood
import Theorems.hex_63.hex_70.Thm_GlobalTheory_CompanionTheory_PlaneSA_Box_af_box
import Theorems.hex_61.hex_92.Thm_GlobalTheory_CompanionTheory_PlaneSA_Box_pi_box

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.Box
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.PlaneSA.Box
theorem _root_.solution (x : AF F) (W : Set (AF F)) (hW : W ∈ 𝓝 x) :
    ∃ T : Finset (Pl F), ∃ U : (u : Pl F) → Set (Kp u),
      (∀ u, U u ∈ 𝓝 (proj u x)) ∧ (∀ w : InfinitePlace F, (Sum.inl w : Pl F) ∈ T) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), (Sum.inr v : Pl F) ∉ T → U (Sum.inr v) ⊆ Ov v) ∧
      ∀ y : AF F, (∀ u ∈ T, proj u y ∈ U u) →
        (∀ v : HeightOneSpectrum (𝓞 F), (Sum.inr v : Pl F) ∉ T → proj (Sum.inr v) y ∈ Ov v) → y ∈ W := by
  classical
  have hW' : W ∈ 𝓝 ((x.1, x.2) : Ainf F × Af F) := hW
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hW'
  obtain ⟨t, ht, hIt⟩ := pi_box (X := fun w : InfinitePlace F => w.Completion) x.1 A hA
  obtain ⟨S, V, hV, hVO, hSV⟩ := af_box x.2 B hB
  refine ⟨Finset.univ.map Function.Embedding.inl ∪ S.map Function.Embedding.inr,
    fun u => match u with
      | .inl w => t w
      | .inr v => V v, ?_, ?_, ?_, ?_⟩
  · rintro (w | v)
    · exact ht w
    · exact hV v
  · intro w
    exact Finset.mem_union_left _ (Finset.mem_map.2 ⟨w, Finset.mem_univ _, rfl⟩)
  · intro v hv
    exact hVO v fun h => hv (Finset.mem_union_right _ (Finset.mem_map.2 ⟨v, h, rfl⟩))
  · intro y hy1 hy2
    have h1 : y.1 ∈ A := hIt y.1 fun w =>
      hy1 (Sum.inl w) (Finset.mem_union_left _ (Finset.mem_map.2 ⟨w, Finset.mem_univ _, rfl⟩))
    have h2 : y.2 ∈ B := by
      refine hSV y.2 (fun v hv => ?_) (fun v hv => ?_)
      · exact hy1 (Sum.inr v) (Finset.mem_union_right _ (Finset.mem_map.2 ⟨v, hv, rfl⟩))
      · by_cases h : (Sum.inr v : Pl F) ∈ Finset.univ.map Function.Embedding.inl ∪
            S.map Function.Embedding.inr
        · rcases Finset.mem_union.1 h with h | h
          · obtain ⟨w, -, hw⟩ := Finset.mem_map.1 h
            cases hw
          · obtain ⟨v', hv', e⟩ := Finset.mem_map.1 h
            cases e
            exact absurd hv' hv
        · exact hy2 v h
    exact hAB (Set.mk_mem_prod h1 h2)
end GlobalTheory.CompanionTheory.PlaneSA.Box
