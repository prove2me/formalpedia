-- Prove2me | Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
-- name    : LeanNct_Auto_Reduction_AToLambda
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T03:56:19.401506+00:00
-- url     : https://prove2.me/theorems/3fbba666-2d3a-503d-aff9-cca82dca9bb4
-- title:
--   ATo Lambda
-- statement:
--   Definitions and structural lemmas for ATo Lambda, from Floris van Doorn, Polona Durcik, Joris Roos, Lenka Slavíková, Christoph Thiele (roos-j/lean-nct; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Norm-variation of multiple ergodic averages for commuting transformations development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace aux_aToLambda
variable {n : ℕ}
def rawShear (i : Fin n) (x : RealVector n) : RealVector n :=
  fun r => if r = i then ∑ q, x q else -x r
lemma rawShear_sum (i : Fin n) (x : RealVector n) :
    ∑ r, rawShear i x r = x i := by
  rw [← Finset.sum_erase_add Finset.univ (rawShear i x) (Finset.mem_univ i)]
  have herase :
      (∑ r ∈ Finset.univ.erase i, rawShear i x r) =
        ∑ r ∈ Finset.univ.erase i, -x r := by
    apply Finset.sum_congr rfl
    intro r hr
    exact if_neg (Finset.mem_erase.mp hr).1
  rw [herase]
  rw [Finset.sum_neg_distrib]
  have hi : rawShear i x i = ∑ q, x q := by simp [rawShear]
  rw [hi]
  change -(∑ r ∈ Finset.univ.erase i, x r) + (∑ q, x q) = x i
  have hsum := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
  rw [← hsum]
  ring
lemma rawShear_involutive (i : Fin n) (x : RealVector n) :
    rawShear i (rawShear i x) = x := by
  funext r
  by_cases hr : r = i
  · subst r
    change (if i = i then ∑ q, rawShear i x q else -(rawShear i x i)) = x i
    rw [if_pos rfl]
    exact rawShear_sum i x
  · simp [rawShear, hr]
noncomputable def rawShearLinearEquiv (i : Fin n) : RealVector n ≃ₗ[ℝ] RealVector n where
  toFun := rawShear i
  invFun := rawShear i
  left_inv := rawShear_involutive i
  right_inv := rawShear_involutive i
  map_add' x y := by
    funext r
    by_cases hr : r = i
    · subst r
      simp [rawShear, Finset.sum_add_distrib]
    · simp [rawShear, hr]
      ring
  map_smul' c x := by
    funext r
    by_cases hr : r = i
    · subst r
      simp [rawShear, Finset.mul_sum]
    · simp [rawShear, hr]
noncomputable def indexPerm (d : ℕ) (i : Fin (d + 1)) :
    Fin (d + 1) ≃ Fin (d + 1) :=
  (finSuccEquiv d).trans (finSuccEquiv' i).symm
noncomputable def coordinatePerm (d : ℕ) (i : Fin (d + 1)) :
    RealVector (d + 1) ≃L[ℝ] RealVector (d + 1) :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (d + 1) => ℝ)
    (indexPerm d i)
noncomputable def coordinate (d : ℕ) (i : Fin (d + 1)) :
    RealVector (d + 1) ≃L[ℝ] RealVector (d + 1) :=
  (coordinatePerm d i).trans (rawShearLinearEquiv i).toContinuousLinearEquiv
noncomputable def coordinateToEuclidean (d : ℕ) (i : Fin (d + 1)) :
    RealVector (d + 1) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (coordinate d i).trans (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm
noncomputable def transformedFunctions {d : ℕ}
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ) :
    Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ := fun i =>
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (coordinateToEuclidean d i) (f i)
def rawTwistedFactor {d : ℕ} (phi : SchwartzMap ℝ ℝ)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ)
    (x : RealVector (d + 1)) (r : ℝ) : ℝ :=
  phi r * ∏ i, f i (WithLp.toLp 2 (x + r • Pi.single i (1 : ℝ)))
def globalChange (d : ℕ) :
    RealVector (d + 1) × (ℝ × ℝ) → RealVector (d + 1) × (ℝ × ℝ) :=
  fun q => (-q.1, (q.2.1 + coordinateSum q.1, q.2.2 + coordinateSum q.1))
def rawTwistedSquareIntegrand {d : ℕ} (phi : SchwartzMap ℝ ℝ)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ)
    (q : RealVector (d + 1) × (ℝ × ℝ)) : ℝ :=
  rawTwistedFactor phi f q.1 q.2.1 * rawTwistedFactor phi f q.1 q.2.2
def rawTwistedAverage {d : ℕ} (phi : SchwartzMap ℝ ℝ)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ)
    (x : RealVector (d + 1)) : ℝ :=
  ∫ r : ℝ, rawTwistedFactor phi f x r
end aux_aToLambda
open aux_aToLambda
end
end Auto


