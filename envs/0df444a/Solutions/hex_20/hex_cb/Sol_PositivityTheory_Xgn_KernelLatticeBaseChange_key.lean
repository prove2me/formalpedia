-- Prove2me | solution 1 for PositivityTheory.Xgn.KernelLatticeBaseChange.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:46:11.48726+00:00
-- url     : https://prove2.me/submissions/c953e851-2804-4271-9bd1-3641a15e63e3

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_57.hex_ec.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelLatticeBaseChange
import Theorems.hex_6b.hex_c7.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_mem_span
import Theorems.hex_4c.hex_6c.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_map_mem
import Theorems.hex_fc.hex_08.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_exists_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelLatticeBaseChange
variable {Ω C : Type} [Field Ω] [Field C] [Algebra Ω C]
namespace PositivityTheory.Xgn.KernelLatticeBaseChange
theorem _root_.solution {o : Type} [CommRing o] [Algebra o C] (RC : Subalgebra o C) {ι κ : Type} [Fintype ι]
    (Δ : AddSubgroup ((ι → Ω) × (κ → Ω))) (M : AddSubgroup (ι → Ω)) (U : Submodule Ω (ι → Ω))
    (hU : Summand M U) (σ : (ι → Ω) →ₗ[Ω] (κ → Ω)) (hσ : ∀ v ∈ M, v ∈ U → (v, σ v) ∈ Δ)
    (hσ' : ∀ x ∈ Δ, x.1 ∈ M ∧ (x.1, σ x.1) ∈ Δ) {x : (ι → C) × (κ → C)}
    (hx : x ∈ spanOver RC (Prod.map (bcMap Ω C ι) (bcMap Ω C κ) '' Δ))
    (hxU : x.1 ∈ Submodule.span C (bcMap Ω C ι '' U)) :
    x ∈ spanOver RC (Prod.map (bcMap Ω C ι) (bcMap Ω C κ) '' {y | y ∈ Δ ∧ y.1 ∈ U}) := by
  obtain ⟨ρ, h1, h2, h3⟩ := hU
  obtain ⟨ρc, hρc⟩ := exists_lift (C := C) ρ
  obtain ⟨σc, hσc⟩ := exists_lift (C := C) σ
  have a2 : ∀ y ∈ Submodule.span C (bcMap Ω C ι '' U), ρc y = y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      rw [hρc, h2 u hu]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul c x _ hx => rw [map_smul, hx]
  let T : ((ι → C) × (κ → C)) →ₗ[C] ((ι → C) × (κ → C)) :=
    LinearMap.prod (ρc ∘ₗ LinearMap.fst C _ _)
      (LinearMap.snd C _ _ - σc ∘ₗ LinearMap.fst C _ _ + σc ∘ₗ ρc ∘ₗ LinearMap.fst C _ _)
  have hT : ∀ y, T y = (ρc y.1, y.2 - σc y.1 + σc (ρc y.1)) := fun y => rfl
  have hTx : T x = x := by
    rw [hT, a2 _ hxU, sub_add_cancel]
  rw [← hTx]
  refine map_mem T ?_ hx
  rintro _ ⟨⟨g, m⟩, hgm, rfl⟩
  obtain ⟨hg, hg'⟩ := hσ' _ hgm
  refine mem_span ⟨(ρ g, m - σ g + σ (ρ g)), ⟨?_, h1 g⟩, ?_⟩
  · have := Δ.add_mem (Δ.sub_mem hgm hg') (hσ _ (h3 g hg) (h1 g))
    simpa using this
  · rw [hT]
    simp only [Prod.map, hρc, hσc, map_add, map_sub]
end PositivityTheory.Xgn.KernelLatticeBaseChange
