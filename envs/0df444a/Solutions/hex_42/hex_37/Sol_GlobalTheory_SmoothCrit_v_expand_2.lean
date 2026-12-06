-- Prove2me | solution 2 for GlobalTheory.SmoothCrit.v_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:00:55.007862+00:00
-- url     : https://prove2.me/submissions/a7f7f1dc-e907-43fe-a532-dfacfc81bf10

import Mathlib
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDeriv
import Definitions.hex_d4.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JacobianCommutation_PCkPartials
import Definitions.hex_7e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmoothVectorsOfLieClosedFamily
import Theorems.hex_b0.hex_e6.Thm_GlobalTheory_SmoothCrit_v_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SmoothCrit
open GlobalTheory.UnitarySmVec GlobalTheory.HolDict
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ} {Hm : Matrix (Fin n) (Fin n) ℂ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {ι : Type} {v : ι → H} {δ : Matrix (Fin n) (Fin n) ℂ → ι → ι}
namespace GlobalTheory.SmoothCrit
theorem _root_.solution (ha : ∀ i X Y, v (δ (X + Y) i) = v (δ X i) + v (δ Y i))
    (hs : ∀ i (c : ℝ) X, v (δ ((c : ℂ) • X) i) = (c : ℂ) • v (δ X i)) (Y : Matrix (Fin n) (Fin n) ℂ) (i : ι) :
    v (δ Y i) = ∑ a, ∑ c, (((Y a c).re : ℂ) • v (δ (single a c 1) i) +
      ((Y a c).im : ℂ) • v (δ (Complex.I • single a c 1) i)) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
  rw [v_sum ha hs]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [v_sum ha hs]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : single a c (Y a c) = ((Y a c).re : ℂ) • single a c 1 + ((Y a c).im : ℂ) • (Complex.I • single a c 1) := by
    rw [smul_smul, ← add_smul, Matrix.smul_single, smul_eq_mul, mul_one, Complex.re_add_im]
  rw [e, ha, hs, hs]
end GlobalTheory.SmoothCrit
