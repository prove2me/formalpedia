-- Prove2me | Definitions.hex_48.hex_d1.Def_PNPMission_SDP_EllipsoidRoundBounds
-- name    : PNPMission_SDP_EllipsoidRoundBounds
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:00:45.308641+00:00
-- url     : https://prove2.me/theorems/48d1de0f-acc3-594d-850b-e2a645a8d143
-- title:
--   SDP solver work: Ellipsoid Round Bounds
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/EllipsoidRoundBounds.lean`).
--
--   Euclidean entry-error and determinant bounds for intermediate ellipsoid rounding.
--   All enumeration in determinant proofs is mathematical, not executable search.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/EllipsoidRoundBounds.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/- Euclidean entry-error and determinant bounds for intermediate ellipsoid rounding.
All enumeration in determinant proofs is mathematical, not executable search. -/
import Mathlib

open Matrix
namespace PNPMission.Ellipsoid

/-- Euclidean norm on the ordinary coordinate functions used by `ell`. -/
noncomputable def eNorm {k : ℕ} (v : Fin k → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k))‖

theorem eNorm_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ eNorm v := norm_nonneg _

theorem eNorm_sq {k : ℕ} (v : Fin k → ℝ) : eNorm v ^ 2 = v ⬝ᵥ v := by
  rw [eNorm,EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct,pow_two]

theorem eNorm_add {k : ℕ} (u v : Fin k → ℝ) : eNorm (u+v) ≤ eNorm u+eNorm v := by
  exact norm_add_le _ _

theorem eNorm_smul {k : ℕ} (a : ℝ) (v : Fin k → ℝ) : eNorm (a • v)=|a| *eNorm v := by
  simp [eNorm,WithLp.toLp_smul,norm_smul,Real.norm_eq_abs]

theorem abs_entry_le_eNorm {k : ℕ} (v : Fin k → ℝ) (i : Fin k) : |v i| ≤ eNorm v := by
  have hi : v i*v i ≤ v ⬝ᵥ v :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  rw [← eNorm_sq] at hi
  have hn := eNorm_nonneg v
  rw [abs_le]
  constructor <;> nlinarith

theorem eNorm_le_of_entries {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hv : ∀ i,|v i|≤B) : eNorm v ≤ (k:ℝ)*B := by
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have hs : v ⬝ᵥ v ≤ (k:ℝ)*B^2 := by
    have h : ∑ i : Fin k,v i*v i ≤ ∑ _i : Fin k,B^2 := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨hl,hh⟩ := abs_le.mp (hv i)
      nlinarith
    simpa [dotProduct] using h
  rw [← eNorm_sq] at hs
  have hp : 0 ≤ (k:ℝ)^2-(k:ℝ) := by nlinarith
  have hh := mul_nonneg hp (sq_nonneg B)
  have hn := eNorm_nonneg v
  have hb : 0 ≤ (k:ℝ)*B := mul_nonneg (by positivity) hB
  apply (sq_le_sq₀ hn hb).mp
  nlinarith

/-- A deliberately conservative rational-friendly operator bound. -/
theorem eNorm_mulVec_entry_bound {k : ℕ} (hk : 1 ≤ k)
    (A : Matrix (Fin k) (Fin k) ℝ) (eps : ℝ) (he : 0 ≤ eps)
    (hA : ∀ i j,|A i j|≤eps) (v : Fin k → ℝ) :
    eNorm (A *ᵥ v) ≤ (k:ℝ)^2*eps*eNorm v := by
  have hb : ∀ i,|(A *ᵥ v) i|≤(k:ℝ)*eps*eNorm v := by
    intro i
    calc |(A *ᵥ v) i| ≤ ∑ j : Fin k,|A i j*v j| := by
          simpa only [Matrix.mulVec,dotProduct] using
            (Finset.abs_sum_le_sum_abs (fun j : Fin k => A i j*v j) Finset.univ)
      _ ≤ ∑ _j : Fin k,eps*eNorm v := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hA i j) (abs_entry_le_eNorm v j) (abs_nonneg _) he
      _ = (k:ℝ)*eps*eNorm v := by simp; ring
  have hn := eNorm_nonneg v
  have h := eNorm_le_of_entries hk (A *ᵥ v) _ (by positivity) hb
  nlinarith

/-- Determinant bounded by the product of column sums of absolute entries. -/
theorem abs_det_le_colsum {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    |A.det| ≤ ∏ i,∑ j,|A j i| := by
  classical
  let abv : AbsoluteValue ℝ ℝ := AbsoluteValue.abs
  let embed : Equiv.Perm (Fin k) → (Fin k → Fin k) := fun p => p
  let weight : (Fin k → Fin k) → ℝ := fun f => ∏ i,|A (f i) i|
  have hi : Function.Injective embed := by
    intro p q h
    apply Equiv.ext
    intro i
    exact congrFun h i
  have hsum : (∑ p : Equiv.Perm (Fin k),weight (embed p)) =
      ∑ f ∈ Finset.univ.image embed,weight f := by
    rw [Finset.sum_image]
    intro p _ q _ h
    exact hi h
  calc |A.det| = abv (∑ p : Equiv.Perm (Fin k),Equiv.Perm.sign p • ∏ i,A (p i) i) := by
        rw [Matrix.det_apply]
        rfl
    _ ≤ ∑ p : Equiv.Perm (Fin k),abv (Equiv.Perm.sign p • ∏ i,A (p i) i) := abv.sum_le _ _
    _ = ∑ p : Equiv.Perm (Fin k),weight (embed p) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [abv.map_units_int_smul,abv.map_prod]
        rfl
    _ = ∑ f ∈ Finset.univ.image embed,weight f := hsum
    _ ≤ ∑ f : Fin k → Fin k,weight f :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intro f _ _; exact Finset.prod_nonneg (fun _ _ => abs_nonneg _))
    _ = ∏ i,∑ j,|A j i| := (Fintype.prod_sum (fun i j => |A j i|)).symm

/-- Close-to-identity entry bounds give a volume-friendly determinant bound. -/
theorem abs_det_near_one {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (eps : ℝ)
    (he : 0 ≤ eps) (hA : ∀ i j,|A i j-(1:Matrix (Fin k) (Fin k) ℝ) i j|≤eps) :
    |A.det| ≤ (1+(k:ℝ)*eps)^k := by
  have hc : ∀ i : Fin k,∑ j,|A j i|≤1+(k:ℝ)*eps := by
    intro i
    calc (∑ j,|A j i|) ≤ ∑ j, (eps+|(1:Matrix (Fin k) (Fin k) ℝ) j i|) := by
          apply Finset.sum_le_sum
          intro j _
          have h := abs_add_le (A j i-(1:Matrix (Fin k) (Fin k) ℝ) j i)
            ((1:Matrix (Fin k) (Fin k) ℝ) j i)
          rw [sub_add_cancel] at h
          linarith [hA j i]
      _ = 1+(k:ℝ)*eps := by
        rw [Finset.sum_add_distrib]
        simp [Matrix.one_apply,apply_ite,add_comm]
  calc |A.det| ≤ ∏ i,∑ j,|A j i| := abs_det_le_colsum A
    _ ≤ ∏ _i : Fin k,(1+(k:ℝ)*eps) :=
      Finset.prod_le_prod (by intro i _; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by intro i _; exact hc i)
    _ = (1+(k:ℝ)*eps)^k := by simp

end PNPMission.Ellipsoid


