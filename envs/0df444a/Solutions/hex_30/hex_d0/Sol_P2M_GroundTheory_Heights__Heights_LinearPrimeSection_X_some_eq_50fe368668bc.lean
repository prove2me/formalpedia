-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LinearPrimeSection_X_some_eq_50fe368668bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:51:04.793131+00:00
-- url     : https://prove2.me/submissions/e80bad17-1cb5-413b-97f3-33cf6e57bbfb

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_d1.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LinearPrimeSection
variable {T : Type} [Fintype T] {k : Type} [Field k]
namespace GroundTheory.Heights₂.Heights.LinearPrimeSection
theorem _root_.solution {m : ℕ} (M : T → Fin m → k) (hM : LinFormsIndep M) (j : Fin m) :
    ∃ c : T → k, (X (some j) : MvPolynomial (Option (Fin m)) k) = ∑ t, C (c t) * ellForm M t := by
  classical
  let L := Matrix.mulVecLin (Matrix.of M)
  have hL : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    apply hM
    intro t
    have := congrFun hw t
    simpa [L, Matrix.mulVec, dotProduct] using this
  obtain ⟨g, hg⟩ := L.exists_leftInverse_of_injective hL
  refine ⟨fun t => g (fun t' => if t = t' then 1 else 0) j, ?_⟩
  have hcoef : ∀ j', ∑ t, g (fun t' => if t = t' then 1 else 0) j * M t j' = if j' = j then 1 else 0 := by
    intro j'
    have h1 := congrArg (fun f => f (Pi.single j' 1) j) hg
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [LinearMap.pi_apply_eq_sum_univ g] at h1
    simp only [L, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h1
    rw [Pi.single_apply] at h1
    have hs : (if j' = j then (1 : k) else 0) = if j = j' then 1 else 0 := by
      rcases eq_or_ne j' j with rfl | hjj
      · simp
      · simp [hjj, hjj.symm]
    rw [hs, ← h1]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [Matrix.col, mul_comm]
  calc (X (some j) : MvPolynomial (Option (Fin m)) k)
      = ∑ j', C (if j' = j then (1 : k) else 0) * X (some j') := by
        simp [apply_ite C]
    _ = ∑ j', C (∑ t, g (fun t' => if t = t' then 1 else 0) j * M t j') * X (some j') := by
        simp_rw [hcoef]
    _ = ∑ t, C (g (fun t' => if t = t' then 1 else 0) j) * ellForm M t := by
        simp only [ellForm, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
end GroundTheory.Heights₂.Heights.LinearPrimeSection
