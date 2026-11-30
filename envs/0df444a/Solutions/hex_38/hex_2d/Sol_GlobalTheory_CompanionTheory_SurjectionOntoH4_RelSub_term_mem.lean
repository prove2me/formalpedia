-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.term_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:02:13.811218+00:00
-- url     : https://prove2.me/submissions/16a0baa1-91f3-4c1f-b0b8-ff234b99d4c1

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_96.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExceptionalIdealLeSpanPosDegree
import Definitions.hex_83.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpan
import Theorems.hex_a3.hex_d6.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_wedge_eq_or

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
variable {K : Type} [Field K] {n d : ℕ}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
theorem _root_.solution (S : Finset (Fin d)) {a : ℕ} (g : Gam n d) (f : Fin a → E n d) (hf : Function.Injective f)
    (hx : ∀ l, 0 ≤ g (Sum.inl l)) (hxf : ∀ i l, f i = Sum.inl l → 0 < g (Sum.inl l))
    (ht : ∀ j, j ∉ S → 0 ≤ g (Sum.inr j)) (htf : ∀ i j, j ∉ S → f i = Sum.inr j → 0 < g (Sum.inr j))
    (hdeg : 1 ≤ tdeg g) : monL K g • wedge (K := K) f ∈ goodSpan K n d S a := by
  classical
  let D : {D : Finset (E n d) // D.card = a} :=
    ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hf]; simp⟩
  have hD : ∀ i, f i ∈ D.1 := fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)
  have hDf : ∀ e ∈ D.1, ∃ i, f i = e := fun e he => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 he
    exact ⟨i, hi⟩
  have hm : monW K g D ∈ goodSpan K n d S a := by
    refine Submodule.subset_span ⟨g, D, ⟨fun l => ⟨hx l, fun h0 hl => ?_⟩, hdeg⟩, ?_, rfl⟩
    · obtain ⟨i, hi⟩ := hDf _ hl
      have := hxf i l hi
      omega
    · intro j hj
      by_contra hS
      have h1 := ht j hS
      rcases (Finset.mem_filter.1 hj).2 with h2 | ⟨h2, h3⟩
      · omega
      · obtain ⟨i, hi⟩ := hDf _ h3
        have := htf i j hS hi
        omega
  rcases wedge_eq_or (K := K) f D hf hD with h | h
  · rw [h]; exact hm
  · rw [h, smul_neg]; exact Submodule.neg_mem _ hm
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
