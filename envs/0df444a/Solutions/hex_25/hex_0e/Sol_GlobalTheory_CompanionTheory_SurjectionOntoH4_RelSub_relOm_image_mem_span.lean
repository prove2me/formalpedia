-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.relOm_image_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:16:18.957406+00:00
-- url     : https://prove2.me/submissions/75fe7e2a-06d1-420c-a837-7c21fb8966c8

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_96.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExceptionalIdealLeSpanPosDegree
import Definitions.hex_83.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpan
import Theorems.hex_01.hex_69.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_gen_mem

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
theorem _root_.solution : ∀ {K : Type} [Field K] {n d : ℕ} (S : Finset (Fin d)) (a : ℕ) (ω : Om K (R0 K n d S) a),
    ω ∈ relOm K (I0 n K S) a → omMap (incl le_top) a ω ∈ Submodule.span K {w : Om K (Lr K n d) a |
      ∃ (g : Gam n d) (D : {D : Finset (E n d) // D.card = a}), good g D.1 ∧ Tset g D.1 ⊆ S ∧ w = monW K g D} := by
  intro K _ n d S a ω hω
  have key : ∀ r : R0 K n d S, omMap (incl le_top) a (r • ω) ∈ goodSpan K n d S a := by
    unfold relOm at hω
    induction hω using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g₀, g, hg, rfl⟩ := hx
      intro r
      have h1 : r • form K g₀ g = form K (r * g₀) g := by unfold form; rw [smul_smul]
      rw [h1]
      refine gen_mem S _ g ?_
      rcases hg with h | h
      · exact Or.inl (Ideal.mul_mem_left _ r h)
      · exact Or.inr h
    | zero => intro r; rw [smul_zero, map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => intro r; rw [smul_add, map_add]; exact Submodule.add_mem _ (hx r) (hy r)
    | smul c x _ hx => intro r; rw [smul_smul]; exact hx (r * c)
  have h1 := key 1
  rw [one_smul] at h1
  exact h1
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
