-- Prove2me | solution 1 for GlobalTheory.CovScal.abs_det_mul_covolume_eq_nat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:11:40.212189+00:00
-- url     : https://prove2.me/submissions/35b2ff58-4d5c-4ed9-a908-f361505d1ddd

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_31.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZlatticeCovolumeEqOfCoprimeScalars

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
open GlobalTheory GlobalTheory.CovScal
namespace GlobalTheory.CovScal
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (A B : Submodule ℤ E) [DiscreteTopology A] [IsZLattice ℝ A]
    [DiscreteTopology B] [IsZLattice ℝ B] (T : E →ₗ[ℝ] E) (hT : ∀ y ∈ A, T y ∈ B) :
    ∃ n : ℕ, |LinearMap.det T| * ZLattice.covolume A μ = n * ZLattice.covolume B μ := by
  classical

  let bA := Module.Free.chooseBasis ℤ A
  let bB := Module.Free.chooseBasis ℤ B
  let b₀ := bA.ofZLatticeBasis ℝ A
  let e := (bB.ofZLatticeBasis ℝ B).indexEquiv b₀
  let bB' := bB.reindex e
  let c := bB'.ofZLatticeBasis ℝ B
  let M : Matrix (Module.Free.ChooseBasisIndex ℤ A) (Module.Free.ChooseBasisIndex ℤ A) ℤ :=
    fun i j => bB'.repr ⟨T (bA j), hT _ (bA j).2⟩ i
  have hb₀ : ((↑) : A → E) ∘ bA = b₀ := funext fun i => (bA.ofZLatticeBasis_apply ℝ A i).symm
  have hc : ((↑) : B → E) ∘ bB' = c := funext fun i => (bB'.ofZLatticeBasis_apply ℝ B i).symm

  have hM : c.toMatrix (T ∘ b₀) = M.map (Int.cast : ℤ → ℝ) := by
    ext i j
    rw [Module.Basis.toMatrix_apply, Matrix.map_apply, Function.comp_apply,
      show b₀ j = ((bA j : A) : E) from bA.ofZLatticeBasis_apply ℝ A j]
    exact bB'.ofZLatticeBasis_repr_apply ℝ B ⟨T (bA j), hT _ (bA j).2⟩ i
  have hdet : LinearMap.det T = b₀.det c * (M.det : ℝ) := by
    have h1 : b₀.det (T ∘ b₀) = LinearMap.det T := by
      rw [b₀.det_comp T b₀, b₀.det_self, mul_one]
    rw [← h1, b₀.det_apply, ← b₀.toMatrix_mul_toMatrix c (T ∘ b₀), Matrix.det_mul,
      ← b₀.det_apply, hM, Int.cast_det]
  have hcA := ZLattice.covolume_eq_det_mul_measureReal A μ bA b₀
  have hcB := ZLattice.covolume_eq_det_mul_measureReal B μ bB' b₀
  rw [hb₀, b₀.det_self, abs_one, one_mul] at hcA
  rw [hc] at hcB
  refine ⟨M.det.natAbs, ?_⟩
  rw [hcA, hcB, hdet, Nat.cast_natAbs, Int.cast_abs, abs_mul]
  ring
end GlobalTheory.CovScal
