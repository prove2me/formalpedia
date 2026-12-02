-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.M2.conj_dSpan
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:57:08.574872+00:00
-- url     : https://prove2.me/submissions/3bf96a76-46bc-4840-93d3-dc9df62c8e52

import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ} {S : Type} [Fintype S]
  [DecidableEq S]
theorem _root_.solution {st : Start A} {X φ τ W Wi s : SlopeTestRemainingChoices S A} (hWW : Wi * W = 1)
    (hk : ∀ M, kMat st M → Commute W M ∧ Commute Wi M ∧ Commute s M)
    (hφ : Commute Wi φ) (hτ : Commute Wi τ)
    (hX : Wi * X * W = X - s) {M : SlopeTestRemainingChoices S A} (hM : M ∈ dSpan st X φ τ) : Wi * M * W ∈ dSpan st X φ τ  := by
  obtain hMs := hM
  unfold dSpan at hM ⊢
  induction hM using Submodule.span_induction with
  | mem x hx =>
    apply Submodule.subset_span
    rcases hx with ⟨a, b, c, ha, hb, hc, rfl⟩ | ⟨c, hc, rfl | rfl⟩
    · left
      refine ⟨a, b, c, ha, hb, hc, ?_⟩
      obtain ⟨a1, a2, a3⟩ := hk a ha
      obtain ⟨b1, b2, b3⟩ := hk b hb
      obtain ⟨c1, c2, c3⟩ := hk c hc
      have E2 : Wi * (X * b - b * X) * W = X * b - b * X := by
        have t1 : Wi * X * b * W = (X - s) * b := by
          calc Wi * X * b * W = Wi * X * (b * W) := by simp only [mul_assoc]
            _ = Wi * X * (W * b) := by rw [← b1.eq]
            _ = (Wi * X * W) * b := by simp only [mul_assoc]
            _ = (X - s) * b := by rw [hX]
        have t2 : Wi * b * X * W = b * (X - s) := by
          calc Wi * b * X * W = (b * Wi) * X * W := by rw [b2.eq]
            _ = b * (Wi * X * W) := by simp only [mul_assoc]
            _ = b * (X - s) := by rw [hX]
        calc Wi * (X * b - b * X) * W = Wi * X * b * W - Wi * b * X * W := by
              simp only [mul_sub, sub_mul, mul_assoc]
          _ = (X - s) * b - b * (X - s) := by rw [t1, t2]
          _ = X * b - b * X + (b * s - s * b) := by noncomm_ring
          _ = X * b - b * X := by rw [b3.eq]; simp
      calc Wi * (a * (X * b - b * X) * c) * W = (Wi * a) * (X * b - b * X) * c * W := by simp only [mul_assoc]
        _ = (a * Wi) * (X * b - b * X) * c * W := by rw [a2.eq]
        _ = a * Wi * (X * b - b * X) * (c * W) := by simp only [mul_assoc]
        _ = a * Wi * (X * b - b * X) * (W * c) := by rw [← c1.eq]
        _ = a * (Wi * (X * b - b * X) * W) * c := by simp only [mul_assoc]
        _ = a * (X * b - b * X) * c := by rw [E2]
    · right
      refine ⟨c, hc, Or.inl ?_⟩
      obtain ⟨c1, c2, c3⟩ := hk c hc
      calc Wi * (φ * c) * W = (Wi * φ) * c * W := by simp only [mul_assoc]
        _ = (φ * Wi) * c * W := by rw [hφ.eq]
        _ = φ * (c * Wi) * W := by rw [← c2.eq]; simp only [mul_assoc]
        _ = φ * c * (Wi * W) := by simp only [mul_assoc]
        _ = φ * c := by rw [hWW, mul_one]
    · right
      refine ⟨c, hc, Or.inr ?_⟩
      obtain ⟨c1, c2, c3⟩ := hk c hc
      calc Wi * (φ * τ * c) * W = (Wi * φ) * τ * c * W := by simp only [mul_assoc]
        _ = φ * (Wi * τ) * c * W := by rw [hφ.eq]; simp only [mul_assoc]
        _ = φ * (τ * Wi) * c * W := by rw [hτ.eq]
        _ = φ * τ * (Wi * c) * W := by simp only [mul_assoc]
        _ = φ * τ * (c * Wi) * W := by rw [c2.eq]
        _ = φ * τ * c * (Wi * W) := by simp only [mul_assoc]
        _ = φ * τ * c := by rw [hWW, mul_one]
  | zero => simp
  | add x y _ _ ihx ihy => rw [mul_add, add_mul]; exact add_mem ihx ihy
  | smul a x _ ih => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ _ ih

