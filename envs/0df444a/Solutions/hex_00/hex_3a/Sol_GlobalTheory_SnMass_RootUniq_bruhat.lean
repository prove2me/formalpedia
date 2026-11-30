-- Prove2me | solution 1 for GlobalTheory.SnMass.RootUniq.bruhat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:04.779406+00:00
-- url     : https://prove2.me/submissions/226baa61-feeb-4f1b-8e71-8835bd900ac2

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_76.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoices
import Theorems.hex_c3.hex_68.Thm_GlobalTheory_SnMass_RootUniq_blockIdx_mono
import Theorems.hex_39.hex_86.Thm_GlobalTheory_SnMass_RootUniq_ptEntry_symm
import Theorems.hex_65.hex_10.Thm_GlobalTheory_SnMass_RootUniq_ptMat_inj
import Theorems.hex_8e.hex_f8.Thm_GlobalTheory_SnMass_RootUniq_pt_perm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp.RootMove
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.RootUniq
namespace GlobalTheory.SnMass.RootUniq
theorem _root_.solution {m : ℕ} (p p' : Point ℂ m) (L U : Matrix (Fin m) (Fin m) ℂ) (hU : ∀ a, U a a = 1)
    (hL0 : ∀ a b, a < b → L a b = 0) (hL1 : ∀ a, L a a = 1) (h : ptMat p * U = L * ptMat p') :
    p = p' ∧ ∀ c d : Fin m, blockIdx p.1 c.val < blockIdx p.1 d.val → U c d = 0 := by
  obtain ⟨σ, h1, h2, h3, h4, h5, -⟩ := pt_perm p
  obtain ⟨τ, k1, -, k3, k4, -, k6⟩ := pt_perm p'
  have e : ∀ a d, ptMat p a (σ a) * U (σ a) d = L a (τ d) * ptMat p' d (τ d) := fun a d => by
    rw [← h5, ← k6, h]
  have hle : ∀ a, (τ (σ a)).val ≤ a.val := fun a => by
    by_contra hlt
    have := e a (σ a)
    rw [hU, mul_one, hL0 _ _ (Fin.lt_def.2 (by omega)), zero_mul] at this
    exact h3 a this
  have hb : Function.Bijective fun a => τ (σ a) :=
    (Function.Involutive.bijective k1).comp (Function.Involutive.bijective h1)
  have hs : ∑ a, (τ (σ a)).val = ∑ a : Fin m, a.val := hb.sum_comp fun a => a.val
  have heq := (Finset.sum_eq_sum_iff_of_le (fun a _ => hle a)).1 hs
  have hτ : ∀ a, τ (σ a) = a := fun a => Fin.ext (heq a (Finset.mem_univ a))
  have hστ : ∀ a, τ a = σ a := fun a => by rw [← hτ (σ a), h1]
  refine ⟨ptMat_inj ?_, fun c d hcd => ?_⟩
  · ext a b
    by_cases hb : b = σ a
    · have := e a (σ a)
      rw [hU, mul_one, hτ, hL1, one_mul] at this
      rw [hb, this]
      exact ptEntry_symm _ _ _
    · rw [h4 a b hb, k4 a b (by rwa [hστ])]
  · have := e (σ c) d
    have hlt : σ c < τ d := by
      rw [hστ, Fin.lt_def]
      by_contra hh
      have := blockIdx_mono p.1 (σ d).val (σ c).val (by omega)
      rw [h2, h2] at this
      omega
    rw [hL0 _ _ hlt, zero_mul, h1] at this
    exact (mul_eq_zero.1 this).resolve_left (by have := h3 (σ c); rwa [h1] at this)
end GlobalTheory.SnMass.RootUniq
