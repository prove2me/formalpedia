-- Prove2me | solution 1 for crossingMult_eq_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:03.93542+00:00
-- url     : https://prove2.me/submissions/394082ca-0878-4300-b498-5cbdc6b498ac

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_30.hex_5f.Thm_finrank_ker_sub_eq_card

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex MeasureTheory
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
theorem _root_.solution {n : ℕ} {V : ℝ → F →L[ℂ] F} {α t : ℝ}
    (e : OrthonormalBasis (Fin n) ℂ F) (lam : Fin n → ℝ)
    (he : ∀ k, V t (e k) = exp (lam k * I) • e k) :
    crossingMult V α t =
      ((Finset.univ.filter fun k => exp (lam k * I) = exp (α * I)).card : ℕ∞) := by
  classical
  have h := finrank_ker_sub_eq_card e (V t) _ he (exp (α * I))
  rw [ContinuousLinearMap.coe_sub, ContinuousLinearMap.coe_smul] at h
  unfold crossingMult
  rw [← Module.finrank_eq_rank, h]
  simp
