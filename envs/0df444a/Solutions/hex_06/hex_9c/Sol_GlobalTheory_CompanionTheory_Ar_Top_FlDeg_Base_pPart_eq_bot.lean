-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.Base.pPart_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:10:30.851692+00:00
-- url     : https://prove2.me/submissions/68270655-ac12-41d2-9133-1d5c4f8d944a

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_07.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGrassFibreDegree
import Definitions.hex_fd.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PConsequences
import Definitions.hex_4e.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHFlProdLinear
import Definitions.hex_9d.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagChainUnitLogIntegral
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.Top.FlDeg.Base
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ} {K : Type} [Fintype K] [DecidableEq K]
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg.Base
theorem _root_.solution (τ : Ψ) (h : 0 < N - 1) (k₀ : K) (hk : ∀ a : K, a = k₀) :
    PPart (fun _ : K => ((τ, ⟨0, h⟩) : FlBlock Ψ N)) = ⊥ := by
  set j : K → FlBlock Ψ N := fun _ => (τ, ⟨0, h⟩) with hj
  have hN : 0 < N := by omega
  let emb : (Σ k, PIdx j k) → Ψ × Fin N × Fin N := fun p => (τ, ⟨0, hN⟩, p.2.1 ⟨0, Nat.succ_pos _⟩)
  have hemb : Function.Injective emb := by
    rintro ⟨a, A⟩ ⟨b, B⟩ hab
    obtain rfl : a = b := (hk a).trans (hk b).symm
    have h3 : A.1 ⟨0, Nat.succ_pos _⟩ = B.1 ⟨0, Nat.succ_pos _⟩ := (Prod.ext_iff.1 (Prod.ext_iff.1 hab).2).2
    have hAB : A = B := by
      refine Subtype.ext (funext fun x => ?_)
      have hx : x = ⟨0, Nat.succ_pos _⟩ := Fin.ext (by have := x.2; simp [j] at this ⊢)
      rw [hx]
      exact h3
    rw [hAB]
  have hy : ∀ p, yPart j p = algebraMap (MvPolynomial (Ψ × Fin N × Fin N) ℚ) (ΩFl Ψ N) (X (emb p)) := by
    intro p
    unfold yPart yFl
    congr 1
    change Matrix.det (n := Fin 1) _ = _
    rw [Matrix.det_fin_one]
    rfl
  have hval : ∀ x : MRing (PIdx j), aeval (yPart j) x = algebraMap (MvPolynomial (Ψ × Fin N × Fin N) ℚ) (ΩFl Ψ N)
      (rename emb (map (Int.castRingHom ℚ) x)) := by
    intro x
    induction x using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f p hf => simp only [map_mul, hf, aeval_X, map_X, rename_X, hy]
  have hcomp : ∀ x : MRing (PIdx j), aeval (fun _ : K => (1 : ΩFl Ψ N)) (mConeMap (yPart j) x) = aeval (yPart j) x := by
    intro x
    induction x using MvPolynomial.induction_on with
    | C a => simp [mConeMap]
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f p hf => simp only [map_mul, hf]; simp [mConeMap]
  unfold PPart mCoordIdeal
  rw [← RingHom.injective_iff_ker_eq_bot]
  intro x y hxy
  have h1 := congrArg (aeval (fun _ : K => (1 : ΩFl Ψ N))) hxy
  rw [hcomp, hcomp, hval, hval] at h1
  have h2 := IsFractionRing.injective (MvPolynomial (Ψ × Fin N × Fin N) ℚ) (ΩFl Ψ N) h1
  exact map_injective _ (RingHom.injective_int _) (rename_injective _ hemb h2)
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.Base
