-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart.exists_perm_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:08:55.836155+00:00
-- url     : https://prove2.me/submissions/eaa02580-9e2e-429f-a418-40a358fa2086

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_60.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPermOfRange
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart
variable {N m : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart
theorem _root_.solution (A : Finset (Fin N)) (f e : Fin m → Fin N) (hf : Function.Injective f)
    (he : Function.Injective e) (hfA : ∀ s, f s ∈ A) (heA : ∀ s, e s ∈ A) :
    ∃ π : Equiv.Perm (Fin N), (∀ s, π (f s) = e s) ∧ (∀ c, c ∉ A → π c = c) ∧ ∀ c ∈ A, π c ∈ A := by
  let f' : Fin m ↪ {x // x ∈ A} := ⟨fun s => ⟨f s, hfA s⟩, fun a b hab => hf (congrArg Subtype.val hab)⟩
  let e' : Fin m ↪ {x // x ∈ A} := ⟨fun s => ⟨e s, heA s⟩, fun a b hab => he (congrArg Subtype.val hab)⟩
  let q : Set.range f' ≃ Set.range e' := f'.toEquivRange.symm.trans e'.toEquivRange
  refine ⟨Equiv.Perm.ofSubtype (Equiv.extendSubtype q), fun s => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · rw [Equiv.Perm.ofSubtype_apply_of_mem _ (hfA s)]
    have hx : (⟨f s, hfA s⟩ : {x // x ∈ A}) = f' s := rfl
    rw [hx, Equiv.extendSubtype_apply_of_mem q (f' s) (Set.mem_range_self s)]
    simp [q, Function.Embedding.toEquivRange_symm_apply_self, e']
    rfl
  · exact Equiv.Perm.ofSubtype_apply_of_not_mem _ hc
  · rw [Equiv.Perm.ofSubtype_apply_of_mem _ hc]
    exact Subtype.property _
end GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart
