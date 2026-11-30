-- Prove2me | solution 1 for GlobalTheory.thetaConeIdeal_isPrime_and_ringKrullDim_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:34:17.775287+00:00
-- url     : https://prove2.me/submissions/94507485-9c6c-4953-b149-0ec0dc659d58

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_a0.hex_03.Def_ReciprocityTheory_ThetaQuasiPeriods_Change
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_6a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ThetaConeIdealIsPrimeAndRingKrullDimLe
import Theorems.hex_d4.hex_56.Thm_GlobalTheory_ThetaCone_eval_mul_of_isHomogeneous
import Theorems.hex_02.hex_17.Thm_GlobalTheory_ThetaCone_differentiable_eval
import Theorems.hex_49.hex_56.Thm_GlobalTheory_ThetaCone_isPrime_and_ringKrullDim_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open ReciprocityTheory.PTheta Complex Matrix Filter Topology
open scoped BigOperators Real
namespace GlobalTheory
theorem _root_.solution :
    (∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), τ ∈ SiegelH (Fin g) → ∀ N : ℕ, 1 ≤ N → (∀ c : Fin g → Fin N, (Differentiable ℂ (fun z => theta (fun i => ((c i : ℕ) : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) • τ)) ∧ ∀ (n n' : Fin g → ℤ) z, (fun z => theta (fun i => ((c i : ℕ) : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) • τ)) (z + τ *ᵥ ofIntVec n + ofIntVec n') = eC (-(N : ℂ) * (ofIntVec n ⬝ᵥ (τ *ᵥ ofIntVec n) / 2 + ofIntVec n ⬝ᵥ z)) * (fun z => theta (fun i => ((c i : ℕ) : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) • τ)) z)) ∧ LinearIndependent ℂ (fun (c : Fin g → Fin N) (z : Fin g → ℂ) => theta (fun i => ((c i : ℕ) : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) • τ))) → (∀ (g n : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), 1 ≤ n → (∀ j, b j ≠ 0) → ∀ (N : ℕ) (f : Fin N → (Fin g → ℂ) → ℂ), (∀ k, (Differentiable ℂ (f k) ∧ (∀ (i : Fin g) z, (f k) (z + Pi.single i 1) = (f k) z) ∧ ∀ (j : Fin g) z, (f k) (z + τ.mulVec (Pi.single j 1)) = b j ^ n * cexp (-(2 * Real.pi * I) * n * z j) * (f k) z)) → LinearIndependent ℂ f → N ≤ n ^ g) → (∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), τ ∈ SiegelH (Fin g) → ∀ N : ℕ, 2 ≤ N → ∀ (I : Ideal (MvPolynomial (Fin g → Fin N) ℂ)), (∀ F, F ∈ I ↔ ∀ (t : ℂ) (z : Fin g → ℂ), MvPolynomial.eval (fun c => t * theta (fun i => ((c i : ℕ) : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) • τ)) F = 0) → I.IsPrime ∧ ringKrullDim (MvPolynomial (Fin g → Fin N) ℂ ⧸ I) ≤ (g + 1 : ℕ)) := by
  intro hA hBd g τ hτ N hN I hI
  let ψ : (Fin g → Fin N) → (Fin g → ℂ) → ℂ := fun c z =>
    theta (fun i => ((c i : ℕ) : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) • τ)
  have hAc := hA g τ hτ N (by omega)
  have hdiff : ∀ c, Differentiable ℂ (ψ c) := fun c => (hAc.1 c).1
  have hquasi : ∀ c (n n' : Fin g → ℤ) z, ψ c (z + τ *ᵥ ofIntVec n + ofIntVec n') =
      eC (-(N : ℂ) * (ofIntVec n ⬝ᵥ (τ *ᵥ ofIntVec n) / 2 + ofIntVec n ⬝ᵥ z)) * ψ c z :=
    fun c => (hAc.1 c).2
  have : Nonempty (Fin g → Fin N) := ⟨fun _ => ⟨0, by omega⟩⟩
  have hne : ∃ c, ψ c ≠ 0 := ⟨Classical.arbitrary _, hAc.2.ne_zero _⟩
  refine ThetaCone.isPrime_and_ringKrullDim_le (φ := ψ) (g := g) (N := N) hdiff hne hI ?_
  intro d hd r F hF hind

  have hscale : ∀ (k : Fin r) (w z : Fin g → ℂ) (l : ℂ), (∀ c, ψ c w = l * ψ c z) →
      MvPolynomial.eval (fun c => ψ c w) (F k) = l ^ d * MvPolynomial.eval (fun c => ψ c z) (F k) := by
    intro k w z l h
    rw [← ThetaCone.eval_mul_of_isHomogeneous (fun c => ψ c z) l (hF k)]
    have hfun : (fun c => ψ c w) = fun c => l * ψ c z := funext h
    rw [hfun]
  have hzero : ofIntVec (0 : Fin g → ℤ) = 0 := by
    funext i
    simp [ofIntVec]
  have hsingle : ∀ j : Fin g, ofIntVec (Pi.single j (1 : ℤ)) = (Pi.single j 1 : Fin g → ℂ) := by
    intro j
    funext i
    by_cases h : i = j
    · subst h
      simp [ofIntVec]
    · simp [ofIntVec, h]
  refine hBd g (N * d) τ (fun j => eC (-(τ j j) / 2)) (Nat.mul_pos (by omega) hd)
    (fun j => Complex.exp_ne_zero _) r (fun k z => MvPolynomial.eval (fun c => ψ c z) (F k))
    (fun k => ⟨ThetaCone.differentiable_eval hdiff (F k), fun i z => ?_, fun j z => ?_⟩) hind
  · have h := hscale k (z + Pi.single i 1) z 1 (fun c => by
      simpa [hzero, hsingle, eC] using hquasi c 0 (Pi.single i 1) z)
    simpa using h
  · have h := hscale k (z + τ.mulVec (Pi.single j 1)) z (eC (-(N : ℂ) * (τ j j / 2 + z j)))
      (fun c => by simpa [hzero, hsingle] using hquasi c (Pi.single j 1) 0 z)
    rw [h]
    congr 1
    simp only [eC, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
end GlobalTheory
