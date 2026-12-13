-- Prove2me | Definitions.hex_b3.hex_05.Def_ECContinuity
-- name    : ECContinuity
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T17:41:37.058494+00:00
-- url     : https://prove2.me/theorems/b305202c-e53c-587b-a519-a3b13d1738ea
-- title:
--   Continuity of entropy under full-rank approximation
-- statement:
--   The topology on finite-dimensional states is induced by their matrices. Functional calculus gives continuity of von Neumann entropy at singular states as well. Mixing with a positive amount of full-rank noise gives the approximations used in the mask estimate.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Theorems 2 and 3 (p. 3), 8 (p. 11) and 9 (p. 13). Supporting Lean modules include QIT.States.Topology, QIT.States.MaximallyMixed, QIT.Information.Entropy.Entropy, QIT.Information.Renyi.RenyiDPI.HighAlpha. Adapted from QuAIR, Lean-QIT, revision c1d59b133b56e3d79efb11ee46a728d290f761f5 (Apache-2.0).

import Definitions.hex_1e.hex_83.Def_DVQuantum
import Mathlib.Tactic

/- QIT.States.Topology -/
section
open scoped Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder
open Matrix

namespace QIT

universe u v

noncomputable section

namespace State

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- States carry the topology induced by their density matrices. -/
instance instTopologicalSpace : TopologicalSpace (State a) :=
  TopologicalSpace.induced State.matrix inferInstance

/-- The matrix projection from states is continuous. -/
@[fun_prop]
theorem continuous_matrix : Continuous (fun ρ : State a => ρ.matrix) :=
  continuous_induced_dom

private theorem matrix_injective :
    Function.Injective (fun ρ : State a => ρ.matrix) := by
  intro ρ σ hρσ
  exact ext hρσ

theorem isEmbedding_matrix :
    Topology.IsEmbedding (fun ρ : State a => ρ.matrix) :=
  Function.Injective.isEmbedding_induced matrix_injective
end State
end
end QIT
end

/- QIT.States.MaximallyMixed -/
section
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

namespace QIT

universe u v

noncomputable section

namespace State

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The normalized maximally mixed state on a nonempty finite system. -/
def maximallyMixed (a : Type u) [Fintype a] [DecidableEq a] [Nonempty a] : State a where
  matrix := (((Fintype.card a : ℝ)⁻¹ : ℝ) : ℂ) • (1 : CMatrix a)
  pos := by
    have hscalar : (0 : ℂ) ≤ (((Fintype.card a : ℝ)⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card a : ℕ))
    exact Matrix.PosSemidef.smul Matrix.PosSemidef.one hscalar
  trace_eq_one := by
    rw [Matrix.trace_smul, Matrix.trace_one]
    have hcard : (Fintype.card a : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    norm_num [hcard]

@[simp]
theorem maximallyMixed_matrix [Nonempty a] :
    (maximallyMixed a).matrix =
      (((Fintype.card a : ℝ)⁻¹ : ℝ) : ℂ) • (1 : CMatrix a) :=
  rfl

/-- The canonical maximally mixed state is positive definite on a nonempty
finite system. -/
theorem maximallyMixed_posDef [Nonempty a] :
    (maximallyMixed a).matrix.PosDef := by
  rw [maximallyMixed_matrix]
  have hcard_pos : 0 < ((Fintype.card a : ℝ)⁻¹) := by
    exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos_iff.mpr inferInstance)
  have hcardC_pos : (0 : ℂ) < (((Fintype.card a : ℝ)⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast hcard_pos
  simpa using
    (Matrix.PosDef.smul (Matrix.PosDef.one : (1 : CMatrix a).PosDef) hcardC_pos)
end State
end
end QIT
end

/- QIT.Information.Entropy.Entropy -/
section
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Matrix

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]
namespace State
private noncomputable def entropyCfcScalar (x : ℝ) : ℝ :=
  -(x * Real.log x / Real.log 2)

private noncomputable def entropyCfcComplex (z : ℂ) : ℂ :=
  (entropyCfcScalar z.re : ℂ)

private theorem entropyCfcScalar_eq_neg_xlog2 (x : ℝ) :
    entropyCfcScalar x = -xlog2 x := by
  unfold entropyCfcScalar xlog2 log2
  by_cases hx : x = 0
  · simp [hx]
  · simp [hx]
    ring

private theorem continuous_entropyCfcScalar : Continuous entropyCfcScalar := by
  unfold entropyCfcScalar
  exact (Real.continuous_mul_log.div_const _).neg

private theorem continuous_entropyCfcComplex : Continuous entropyCfcComplex := by
  unfold entropyCfcComplex
  exact Complex.continuous_ofReal.comp (continuous_entropyCfcScalar.comp Complex.continuous_re)

private theorem vonNeumann_eq_cfc_trace (ρ : State a) :
    ρ.vonNeumann = ((cfc entropyCfcComplex ρ.matrix).trace).re := by
  rw [State.vonNeumann]
  have hreal :
      cfc entropyCfcScalar ρ.matrix = cfc entropyCfcComplex ρ.matrix :=
    cfc_real_eq_complex (a := ρ.matrix) entropyCfcScalar
      (ha := ρ.pos.isHermitian.isSelfAdjoint)
  rw [← hreal]
  have hcfc :
      cfc entropyCfcScalar ρ.matrix =
        ρ.pos.isHermitian.cfc entropyCfcScalar :=
    Matrix.IsHermitian.cfc_eq (𝕜 := ℂ) ρ.pos.isHermitian entropyCfcScalar
  rw [hcfc]
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul]
  rw [Matrix.trace_diagonal]
  simp only [Function.comp_apply, entropyCfcScalar_eq_neg_xlog2]
  simp [Finset.sum_neg_distrib]

/-- Eigenvalues of a state sum to one. -/
private lemma eigenvalue_sum (ρ : State a) :
    ∑ i, ρ.pos.isHermitian.eigenvalues i = 1 := by
  have hc : (∑ i, ((ρ.pos.isHermitian.eigenvalues i : ℝ) : ℂ)) = 1 := by
    exact ρ.pos.isHermitian.trace_eq_sum_eigenvalues.symm.trans ρ.trace_eq_one
  exact Complex.ofReal_injective (by simpa using hc)

/-- Eigenvalues of a state are bounded above by one. -/
private lemma eigenvalue_le_one (ρ : State a) (i : a) :
    ρ.pos.isHermitian.eigenvalues i ≤ 1 := by
  have hnonneg (j : a) : 0 ≤ ρ.pos.isHermitian.eigenvalues j :=
    ρ.pos.eigenvalues_nonneg j
  have hsum : ∑ j, ρ.pos.isHermitian.eigenvalues j = 1 :=
    eigenvalue_sum ρ
  calc ρ.pos.isHermitian.eigenvalues i
      ≤ ρ.pos.isHermitian.eigenvalues i
        + ∑ j ∈ Finset.univ.erase i, ρ.pos.isHermitian.eigenvalues j :=
          le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => hnonneg j))
    _ = ∑ j, ρ.pos.isHermitian.eigenvalues j := by
          rw [add_comm]
          exact Finset.sum_erase_add (s := Finset.univ)
            (f := fun j => ρ.pos.isHermitian.eigenvalues j) (Finset.mem_univ i)
    _ = 1 := hsum

private theorem spectrum_subset_stateInterval (ρ : State a) :
    spectrum ℂ ρ.matrix ⊆ Complex.ofReal '' Set.Icc (0 : ℝ) 1 := by
  intro z hz
  rw [ρ.pos.isHermitian.spectrum_eq_image_range] at hz
  rcases hz with ⟨x, ⟨i, rfl⟩, rfl⟩
  exact ⟨ρ.pos.isHermitian.eigenvalues i,
    ⟨ρ.pos.eigenvalues_nonneg i, eigenvalue_le_one ρ i⟩, rfl⟩

/-- Von Neumann entropy is continuous on finite-dimensional density states. -/
theorem vonNeumann_continuous : Continuous (fun ρ : State a => ρ.vonNeumann) := by
  let K : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) 1
  have hK : IsCompact K :=
    CompactIccSpace.isCompact_Icc.image Complex.continuous_ofReal
  have hcfc : Continuous fun ρ : State a =>
      (cfc entropyCfcComplex (ρ.matrix : Matrix a a ℂ) : Matrix a a ℂ) := by
    exact Continuous.cfc' (A := Matrix a a ℂ) (p := IsStarNormal)
      (s := K) hK entropyCfcComplex State.continuous_matrix
      (fun ρ => spectrum_subset_stateInterval ρ)
      (continuous_entropyCfcComplex.continuousOn)
      (fun ρ => ρ.pos.isHermitian.isSelfAdjoint.isStarNormal)
  have htrace : Continuous fun ρ : State a =>
      ((cfc entropyCfcComplex ρ.matrix).trace).re :=
    Complex.continuous_re.comp (Continuous.matrix_trace hcfc)
  exact htrace.congr fun ρ => (vonNeumann_eq_cfc_trace ρ).symm

end State
end
end QIT
end

/- QIT.Information.Renyi.RenyiDPI.HighAlpha -/
section
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix
namespace QIT
universe u v w
noncomputable section
variable {a : Type u} [Fintype a] [DecidableEq a]
namespace State
/-- Affine regularization of a state matrix by a fixed noise state. -/
def regularizedStateMatrix (ρ ω : State a) (ε : ℝ) : CMatrix a :=
  (((1 - ε : ℝ) : ℂ) • ρ.matrix) + (((ε : ℝ) : ℂ) • ω.matrix)

/-- The affine regularization matrix is a normalized state when
`0 ≤ ε ≤ 1`. -/
def regularizedWithState (ρ ω : State a) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : State a where
  matrix := regularizedStateMatrix ρ ω ε
  pos := by
    unfold regularizedStateMatrix
    have hleft : (0 : ℂ) ≤ ((1 - ε : ℝ) : ℂ) := by
      exact_mod_cast sub_nonneg.mpr hε1
    have hright : (0 : ℂ) ≤ ((ε : ℝ) : ℂ) := by
      exact_mod_cast hε0
    exact Matrix.PosSemidef.add
      (Matrix.PosSemidef.smul ρ.pos hleft)
      (Matrix.PosSemidef.smul ω.pos hright)
  trace_eq_one := by
    unfold regularizedStateMatrix
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      ρ.trace_eq_one, ω.trace_eq_one]
    norm_num

theorem regularizedWithState_posDef_of_noise
    (ρ ω : State a) (hω : ω.matrix.PosDef) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hεpos : 0 < ε) :
    (regularizedWithState ρ ω ε hε0 hε1).matrix.PosDef := by
  unfold regularizedWithState regularizedStateMatrix
  have hleft : (0 : ℂ) ≤ ((1 - ε : ℝ) : ℂ) := by
    exact_mod_cast sub_nonneg.mpr hε1
  have hright : (0 : ℂ) < ((ε : ℝ) : ℂ) := by
    exact_mod_cast hεpos
  exact Matrix.PosDef.posSemidef_add
    (Matrix.PosSemidef.smul ρ.pos hleft)
    (Matrix.PosDef.smul hω hright)
end State
end
end QIT
end


