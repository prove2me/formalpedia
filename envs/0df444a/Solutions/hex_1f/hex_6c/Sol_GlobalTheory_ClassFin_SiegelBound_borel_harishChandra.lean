-- Prove2me | solution 1 for GlobalTheory.ClassFin.SiegelBound.borel_harishChandra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:13:33.451962+00:00
-- url     : https://prove2.me/submissions/d451d429-c87c-4532-954e-9898202237bb

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MatrixKroneckerPowerTensorActionAlgebra
import Definitions.hex_f8.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_BorelHarishChandra
import Theorems.hex_e4.hex_2e.Thm_GlobalTheory_ClassFin_SiegelBound_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.SiegelBound
variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : Type}
namespace GlobalTheory.ClassFin.SiegelBound
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [LinearOrder ι] (m : ℕ) (d : Fin m → ℕ) (v : TIdx ι d → ℂ), (∀ C : ℝ, ∃ C' : ℝ, ∀ y : Matrix ι ι ℂ, y.det = 1 → nsq (act d v y) ≤ C → ∃ h : Matrix ι ι ℂ, h.det = 1 ∧ act d v h = v ∧ ∀ i j, ‖(h * y) i j‖ ≤ C') → (∀ g : Matrix ι ι ℂ, g.det = 1 → act d v g = v → act d v gᴴ = v) → ∀ C c : ℝ, 0 < c → ∃ C' : ℝ, ∀ (k : Matrix ι ι ℝ) (a : ι → ℝ) (n : Matrix ι ι ℝ), IsSiegel C k a n → (∀ j, act d v ((k * diagonal a * n).map (fun r : ℝ => (r : ℂ))) j = 0 ∨ c ≤ ‖act d v ((k * diagonal a * n).map (fun r : ℝ => (r : ℂ))) j‖) → nsq (act d v ((k * diagonal a * n).map (fun r : ℝ => (r : ℂ)))) ≤ C' := by
  intro ι _ _ _ m d v h1 h2 C c hc
  let φ : Matrix ι ι ℝ →+* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix
  have hφ : ∀ y : Matrix ι ι ℝ, y.map (fun r : ℝ => (r : ℂ)) = φ y := fun _ => rfl
  have hφa : ∀ (y : Matrix ι ι ℝ) i j, φ y i j = (y i j : ℂ) := fun _ _ _ => rfl
  have hφd : ∀ y : Matrix ι ι ℝ, y.det = 1 → (φ y).det = 1 := fun y hy => by
    rw [← RingHom.map_det, hy, map_one]
  have hφh : ∀ y : Matrix ι ι ℝ, (φ y)ᴴ = φ yᵀ := fun y => by
    ext i j; simp [hφa]
  have hφdiag : ∀ a : ι → ℝ, φ (diagonal a) = diagonal fun i => (a i : ℂ) := fun a => by
    ext i j; by_cases hij : i = j <;> simp [hφa, diagonal_apply, hij]
  simp only [hφ, map_mul]
  let S := {p : Matrix ι ι ℝ × (ι → ℝ) × Matrix ι ι ℝ // IsSiegel C p.1 p.2.1 p.2.2 ∧
    ∀ j, act d v (φ p.1 * φ (diagonal p.2.1) * φ p.2.2) j = 0 ∨
      c ≤ ‖act d v (φ p.1 * φ (diagonal p.2.1) * φ p.2.2) j‖}
  have ratio : ∀ t : S, ∀ i j, t.1.2.2 i j = 0 ∨ t.1.2.1 i * (t.1.2.1 j)⁻¹ ≤ max 1 C := by
    intro t i j
    have hs := t.2.1
    rcases lt_trichotomy i j with h | h | h
    · right
      rw [← div_eq_mul_inv, div_le_iff₀ (hs.pos j)]
      exact (hs.le i j h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hs.pos j).le)
    · right; subst h; rw [mul_inv_cancel₀ (hs.pos i).ne']; exact le_max_left _ _
    · left; exact hs.lower i j h
  have nrm : ∀ t : S, ∀ i, ‖(t.1.2.1 i : ℂ)‖ = t.1.2.1 i := fun t i => by
    rw [Complex.norm_real, Real.norm_of_nonneg (t.2.1.pos i).le]
  obtain ⟨C', hC'⟩ := core (T := S) d v h1 h2 c hc (fun t => φ t.1.1) (fun t => φ t.1.2.2)
    (fun t => φ (diagonal t.1.2.1)) (fun t i => ((t.1.2.1 i : ℂ))⁻¹)
    (fun t => by rw [hφh, ← map_mul, t.2.1.orth, map_one])
    (fun t => hφd _ t.2.1.det_k)
    (fun t => hφd _ (by
      rw [det_of_upperTriangular (fun i j h => t.2.1.lower i j h)]
      simp [t.2.1.diag]))
    (fun t => hφd _ (by rw [det_diagonal, t.2.1.prod_eq]))
    (fun t => by rw [hφh, diagonal_transpose])
    (fun t => by
      rw [hφdiag, diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i
      exact mul_inv_cancel₀ (by exact_mod_cast (t.2.1.pos i).ne'))
    ⟨C, fun t i j => by beta_reduce; rw [hφa, Complex.norm_real]; exact t.2.1.bdd i j⟩
    ⟨max 1 C * max 1 C, fun t i j => by
      simp only [hφdiag, mul_diagonal, diagonal_mul, hφa, norm_mul, norm_inv, nrm]
      rcases ratio t i j with h | h
      · rw [h]; simp
      · have hp := (t.2.1.pos i).le
        have hq := (t.2.1.pos j).le
        have hn : ‖(t.1.2.2 i j : ℂ)‖ ≤ max 1 C := by
          rw [Complex.norm_real]; exact (t.2.1.bdd i j).trans (le_max_right _ _)
        calc _ = (t.1.2.1 i * (t.1.2.1 j)⁻¹) * ‖(t.1.2.2 i j : ℂ)‖ := by ring
          _ ≤ _ := by gcongr⟩
    ⟨max 1 C * max 1 C * max 1 C, fun t i j => by
      simp only [hφdiag, mul_diagonal, diagonal_mul, hφa, norm_mul, norm_inv, nrm]
      rcases ratio t i j with h | h
      · rw [h]; simp
      · have hp := (t.2.1.pos i).le
        have hq := (t.2.1.pos j).le
        have hn : ‖(t.1.2.2 i j : ℂ)‖ ≤ max 1 C := by
          rw [Complex.norm_real]; exact (t.2.1.bdd i j).trans (le_max_right _ _)
        calc _ = (t.1.2.1 i * (t.1.2.1 j)⁻¹) * (t.1.2.1 i * (t.1.2.1 j)⁻¹) * ‖(t.1.2.2 i j : ℂ)‖ := by ring
          _ ≤ _ := by gcongr⟩
    (fun t => t.2.2)
  exact ⟨C', fun k a n hs hw => hC' ⟨(k, a, n), hs, hw⟩⟩
end GlobalTheory.ClassFin.SiegelBound
