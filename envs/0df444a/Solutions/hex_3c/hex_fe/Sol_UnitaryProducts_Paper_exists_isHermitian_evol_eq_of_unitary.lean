-- Prove2me | solution 1 for UnitaryProducts.Paper.exists_isHermitian_evol_eq_of_unitary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:33:36.211137+00:00
-- url     : https://prove2.me/submissions/05529871-ce36-44f9-9eee-edca8728f828

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
public import Theorems.hex_58.hex_bd.Thm_UnitaryProducts_exists_isHermitian_evol_eq
public import Theorems.hex_8c.hex_6a.Thm_UnitaryProducts_exp_neg_I_mul_argBranch
public import Theorems.hex_40.hex_10.Thm_UnitaryProducts_toIocMod_eq_of_abs_lt


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Filter MeasureTheory
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution {U : 𝕄} (hU : star U * U = 1) :
    ∃ A : 𝕄, A.IsHermitian ∧ UnitaryProducts.evol A 1 = U := by
  -- `matrixCStarAlgebra` is the C*-algebra structure built from the `Matrix.Norms.L2Operator`
  -- instances, so its norm is the ℓ² operator norm used everywhere else; it is needed for
  -- `spectrum.subset_circle_of_unitary` and the continuous functional calculus.
  letI := UnitaryProducts.matrixCStarAlgebra d
  -- Step 1: the spectrum is finite, so some β ∈ (-π, π) is not the argument of an eigenvalue.
  have hfin : (spectrum ℂ U).Finite := Matrix.finite_spectrum U
  obtain ⟨β, hβ, hβs⟩ := ((Set.Ioo_infinite (by linarith [Real.pi_pos] : -π < π)).diff
    (hfin.image Complex.arg)).nonempty
  -- Step 2: each spectral point is `e^{i(α + ψ)}` with `|ψ| < π`, where `α = β - π`.
  have key : ∀ z ∈ spectrum ℂ U,
      z = Complex.exp ((((β - π) + (z * Complex.exp (-((β - π : ℝ) : ℂ) * I)).arg : ℝ) : ℂ) * I) ∧
        |(z * Complex.exp (-((β - π : ℝ) : ℂ) * I)).arg| < π := by
    intro z hz
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp
      (spectrum.subset_circle_of_unitary (𝕜 := ℂ) (Unitary.mem_iff.mpr ⟨hU, mul_eq_one_comm.mp hU⟩)
        hz)
    have hzexp : z = Complex.exp ((((β - π) + (z * Complex.exp (-((β - π : ℝ) : ℂ) * I)).arg : ℝ)
        : ℂ) * I) := by
      conv_lhs => rw [← UnitaryProducts.exp_neg_I_mul_argBranch (α := β - π) hz1]
      rw [UnitaryProducts.argBranch]; congr 1; push_cast; ring
    refine ⟨hzexp, abs_lt.mpr ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) ?_⟩⟩
    intro hpi
    rw [hpi, show β - π + π = β by ring] at hzexp
    refine hβs ⟨z, hz, ?_⟩
    rw [hzexp, Complex.arg_exp_mul_I, UnitaryProducts.toIocMod_eq_of_abs_lt (abs_lt.mpr hβ)]
  -- Step 3: r, the largest |ψ| over the finite spectrum, is below π.
  set f : ℂ → ℝ := fun z ↦ |(z * Complex.exp (-((β - π : ℝ) : ℂ) * I)).arg| with hf
  set S : Finset ℝ := insert 0 (hfin.toFinset.image f) with hS
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  have hle : ∀ z ∈ spectrum ℂ U, f z ≤ S.max' hSne := fun z hz ↦
    S.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (hfin.mem_toFinset.mpr hz)))
  have hr0 : 0 ≤ S.max' hSne := S.le_max' _ (Finset.mem_insert_self _ _)
  have hr : S.max' hSne < π := by
    refine (Finset.max'_lt_iff _ _).mpr fun y hy ↦ ?_
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Real.pi_pos
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      exact (key z (hfin.mem_toFinset.mp hz)).2
  -- Step 4: `exists_isHermitian_evol_eq` takes A = cfc (argBranch α) U, a Hermitian logarithm
  -- of U whose branch cut misses the spectrum.
  exact (UnitaryProducts.exists_isHermitian_evol_eq (α := β - π) hr0 hr hU fun z hz ↦
    ⟨_, ⟨by linarith [(abs_le.mp (hle z hz)).1], by linarith [(abs_le.mp (hle z hz)).2]⟩,
      (key z hz).1⟩).imp fun A h ↦ ⟨h.1, h.2.2⟩
end UnitaryProducts.Paper
