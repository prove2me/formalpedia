-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RiemannForm.mem_span_integer_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:16:42.628045+00:00
-- url     : https://prove2.me/submissions/80deb61a-355e-4696-bc7c-cfdcb29f2eb8

import Mathlib
import Definitions.hex_45.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAdaptedUnimodular
import Definitions.hex_57.hex_38.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RiemannFormHermitianLattice
import Theorems.hex_95.hex_29.Thm_GlobalTheory_CompanionTheory_ToricBasis_exists_adapted_unimodular
import Theorems.hex_96.hex_3e.Thm_GlobalTheory_CompanionTheory_ToricBasis_mulVec_eq_zero_of_quad


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RiemannForm
namespace GlobalTheory.CompanionTheory.RiemannForm
theorem _root_.solution {g : ℕ} (Bs : Matrix (Fin g) (Fin g) ℤ)
    (hB : (Bs.map (fun x : ℤ => (x : ℝ))).PosSemidef) (n : Fin g → ℝ)
    (hn : Bs.map (fun x : ℤ => (x : ℝ)) *ᵥ n = 0) :
    n ∈ Submodule.span ℝ {p : Fin g → ℝ | ∃ v : Fin g → ℤ, Bs *ᵥ v = 0 ∧ p = fun k => (v k : ℝ)} := by
  classical
  obtain ⟨r, s, e, Q, hQ, hz, hP⟩ :=
    ToricBasis.exists_adapted_unimodular g Unit (fun _ => Bs) (fun _ => hB)
  simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul] at hP
  have hz' := fun k l => (hz () k l).1
  have hz'' := fun k l => (hz () k l).2
  let Qr : Matrix (Fin g) (Fin g) ℝ := Q.map (fun x : ℤ => (x : ℝ))
  have hdet : IsUnit Qr.det := by
    have h : Qr.det = ((Q.det : ℤ) : ℝ) := by
      have := (Int.castRingHom ℝ).map_det Q
      simpa [RingHom.mapMatrix_apply] using this.symm
    rw [h]
    exact hQ.map (Int.castRingHom ℝ)
  let w := Qr⁻¹ *ᵥ n
  have hw : Qr *ᵥ w = n := by
    simp only [w, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  let q : Fin r ⊕ Fin s → Fin g → ℤ := fun a i => Q i (e a)
  have hent : ∀ a c, ((Qᵀ * Bs * Q).submatrix e e) a c = q a ⬝ᵥ Bs *ᵥ q c := by
    intro a c
    rw [Matrix.mul_assoc]
    simp only [submatrix_apply, mul_apply, transpose_apply, q, dotProduct, mulVec]
  have hnsum : n = ∑ a, w (e a) • (fun i => (q a i : ℝ)) := by
    rw [← hw]
    funext i
    simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Qr, map_apply, q]
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hcast : ∀ a c, (fun i => (q a i : ℝ)) ⬝ᵥ (Bs.map (fun x : ℤ => (x : ℝ))) *ᵥ (fun i => (q c i : ℝ))
      = ((q a ⬝ᵥ Bs *ᵥ q c : ℤ) : ℝ) := by
    intro a c
    simp [dotProduct, mulVec]
  let x : Fin r → ℝ := fun l => w (e (Sum.inl l))
  have hPx : ((((Qᵀ * Bs * Q).submatrix e e).toBlocks₁₁).map (fun x : ℤ => (x : ℝ))) *ᵥ x = 0 := by
    funext l
    have h0 : (fun i => (q (Sum.inl l) i : ℝ)) ⬝ᵥ (Bs.map (fun x : ℤ => (x : ℝ))) *ᵥ n = 0 := by
      rw [hn, dotProduct_zero]
    rw [hnsum, mulVec_sum, dotProduct_sum, Fintype.sum_sum_type] at h0
    simp only [mulVec_smul, dotProduct_smul, hcast, ← hent, smul_eq_mul, hz'', Int.cast_zero,
      mul_zero, Finset.sum_const_zero, add_zero] at h0
    simp only [mulVec, dotProduct, map_apply, toBlocks₁₁, of_apply, Pi.zero_apply]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h0
    simp only [x]
    ring
  have hx : x = 0 := by
    by_contra hx
    have := hP.dotProduct_mulVec_pos hx
    rw [hPx, dotProduct_zero] at this
    exact lt_irrefl _ this
  rw [hnsum, Fintype.sum_sum_type]
  have hl : ∀ l, w (e (Sum.inl l)) = 0 := fun l => congrFun hx l
  simp only [hl, zero_smul, Finset.sum_const_zero, zero_add]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q (Sum.inr k), ?_, rfl⟩)
  apply ToricBasis.mulVec_eq_zero_of_quad hB
  rw [← hent]
  exact hz' k _
end GlobalTheory.CompanionTheory.RiemannForm
