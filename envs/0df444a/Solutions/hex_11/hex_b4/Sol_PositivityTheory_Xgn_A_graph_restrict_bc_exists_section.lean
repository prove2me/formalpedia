-- Prove2me | solution 1 for PositivityTheory.Xgn.A_graph_restrict_bc.exists_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:28:40.171825+00:00
-- url     : https://prove2.me/submissions/e556635a-1e95-47e0-a9a4-82a2be9d4851

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Theorems.hex_43.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_exists_dualBasis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_graph_restrict_bc
namespace PositivityTheory.Xgn.A_graph_restrict_bc
theorem _root_.solution {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)
    {V Z : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup Z] [Module Ω Z]
    (Δ : AddSubgroup (V × Z)) (N : ℕ) (hΔ : ∀ a ∈ R, ∀ v ∈ Δ, a • v ∈ Δ)
    (hL : LocFree R N (Δ.map (AddMonoidHom.fst V Z))) :
    ∃ σ : V →ₗ[Ω] Z, ∀ v ∈ Δ.map (AddMonoidHom.fst V Z), (v, σ v) ∈ Δ := by
  let L : Submodule R V :=
    { carrier := Δ.map (AddMonoidHom.fst V Z)
      add_mem' := fun ha hb => AddSubgroup.add_mem _ ha hb
      zero_mem' := AddSubgroup.zero_mem _
      smul_mem' := fun a x hx => hL.1 a a.2 x hx }
  have hL' : LocFree R N L.toAddSubgroup := hL
  obtain ⟨k, φ, v, hφ, hv⟩ := LocFreeProj.exists_dualBasis hL'
  have hz : ∀ i, ∃ z : Z, ((v i : V), z) ∈ Δ := by
    intro i
    obtain ⟨⟨x, z⟩, hx, h⟩ := (v i).2
    have h' : x = v i := h
    exact ⟨z, h' ▸ hx⟩
  choose z hz using hz
  refine ⟨∑ i, (φ i).smulRight (z i), fun e he => ?_⟩
  have : (e, (∑ i, (φ i).smulRight (z i)) e) = ∑ i, φ i e • ((v i : V), z i) := by
    ext
    · simp [Prod.fst_sum, hv]
    · simp [Prod.snd_sum]
  rw [this]
  exact AddSubgroup.sum_mem _ fun i _ => hΔ _ (hφ i e he) _ (hz i)
end PositivityTheory.Xgn.A_graph_restrict_bc
