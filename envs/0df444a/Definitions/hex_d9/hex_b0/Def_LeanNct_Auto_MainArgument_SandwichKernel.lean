-- Prove2me | Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
-- name    : LeanNct_Auto_MainArgument_SandwichKernel
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T03:56:18.509071+00:00
-- url     : https://prove2.me/theorems/d9b0ad1a-3bbd-54f6-9902-99e81168571f
-- title:
--   Sandwich Kernel
-- statement:
--   Definitions and structural lemmas for Sandwich Kernel, from Floris van Doorn, Polona Durcik, Joris Roos, Lenka Slavíková, Christoph Thiele (roos-j/lean-nct; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Norm-variation of multiple ergodic averages for commuting transformations development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
abbrev RealPlane := ℝ × ℝ
abbrev SequencePair := Fin 2 → ℤ → ℝ
abbrev DoubleSequence (k : ℕ) := Fin k → ℤ → RealPlane → ℝ
abbrev KernelSequence (k : ℕ) := ℤ → MKernel k
def MemDoubleSequence (k : ℕ) (X : DoubleSequence k) : Prop :=
  ∀ i j, Auto.MemW0 (X i j)
def MemKernelSequence (k : ℕ) (M : KernelSequence k) : Prop :=
  ∀ j, Auto.MemW0 (M j)
structure GeometricParameters (n : ℕ) where
  k : ℕ
  one_le_k : 1 ≤ k
  k_le_n : k ≤ n
  orientation : Fin k → Fin 2
  scales : Fin k → SequencePair
  scales_spaced : ∀ i r, SpacedSequence (scales i r)
  finite_distance : ∀ i,
    SequenceDistance (scales i 0) (scales i 1) < ⊤
noncomputable def sequencePairDistance (a : SequencePair) : WithTop ℕ :=
  SequenceDistance (a 0) (a 1)
noncomputable def geometricDelta {n : ℕ} (γ : GeometricParameters n) : ℕ :=
  1 + ∑ i, (sequencePairDistance (γ.scales i)).untop (ne_of_lt (γ.finite_distance i))
noncomputable def W (u : Fin 2) (v : RealPlane) : RealPlane :=
  if u = 0 then v else
    ((v.1 + v.2) / Real.sqrt 2, (-v.1 + v.2) / Real.sqrt 2)
noncomputable def aux_WOneContinuousLinearEquiv : RealPlane ≃L[ℝ] RealPlane where
  toFun := fun v =>
    ((v.1 + v.2) / Real.sqrt 2, (-v.1 + v.2) / Real.sqrt 2)
  invFun := fun v =>
    ((v.1 - v.2) / Real.sqrt 2, (v.1 + v.2) / Real.sqrt 2)
  left_inv := by
    rintro ⟨x, y⟩
    ext <;> dsimp
    all_goals
      have hroot : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      have hsq : (Real.sqrt 2) ^ 2 = 2 := by norm_num
      field_simp
      rw [hsq]
      ring
  right_inv := by
    rintro ⟨x, y⟩
    ext <;> dsimp
    all_goals
      have hroot : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      have hsq : (Real.sqrt 2) ^ 2 = 2 := by norm_num
      field_simp
      rw [hsq]
      ring
  map_add' := by
    rintro ⟨x, y⟩ ⟨z, w⟩
    ext <;> dsimp <;> ring
  map_smul' := by
    rintro c ⟨x, y⟩
    ext <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
noncomputable def aux_WContinuousLinearEquiv (u : Fin 2) : RealPlane ≃L[ℝ] RealPlane :=
  if u = 0 then ContinuousLinearEquiv.refl ℝ RealPlane else aux_WOneContinuousLinearEquiv
noncomputable def twoDimensionalGaussian (q : Fin 2 → ℝ) (u : Fin 2) (v : RealPlane) : ℝ :=
  gaussianRescale (q 0) (W u v).1 * gaussianRescale (q 1) (W u v).2
noncomputable def gammaGaussian {n : ℕ} (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) :
    RealPlane → ℝ :=
  twoDimensionalGaussian (fun r => γ.scales i r j) (γ.orientation i)
noncomputable def sandwichKernel {n : ℕ} (γ : GeometricParameters n) (X : DoubleSequence γ.k)
    (i : Fin γ.k) : KernelSequence γ.k := fun j y =>
  (∏ m ∈ Finset.univ.filter (fun m => m < i), gammaGaussian γ m j (y.1 m, y.2 m)) *
    X i j (y.1 i, y.2 i) *
  ∏ m ∈ Finset.univ.filter (fun m => i < m), gammaGaussian γ m (j - 1) (y.1 m, y.2 m)
noncomputable def gaussianDifference {n : ℕ} (γ : GeometricParameters n) : DoubleSequence γ.k :=
  fun i j v => gammaGaussian γ i (j - 1) v - gammaGaussian γ i j v
noncomputable def kernelSequenceSeminorm (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (M : KernelSequence k) : ℝ≥0∞ :=
  ⨆ J : {J : ℕ // 0 < J}, ⨆ F : NormalizedFunctionTuple n,
    ENNReal.ofReal
      (min 1 (Real.rpow (J.1 : ℝ) (-1 + (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1))) *
        |prismForm n k hk hkn
          (fun y => ∑ j ∈ Finset.range J.1, M (j : ℤ) y)
           (fun i => F.1 i)|)
noncomputable def aux_balancedScale (a : ℝ) (v : RealPlane) : RealPlane :=
  (a⁻¹ * v.1, a * v.2)
noncomputable def aux_gammaBoundaryProduct {n : ℕ} (γ : GeometricParameters n) (j : ℤ) :
    MKernel γ.k := fun y =>
  ∏ m, gammaGaussian γ m j (y.1 m, y.2 m)
noncomputable def aux_positiveTermsOutside {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) : MKernel (γ.k - 1) :=
  let hK : γ.k - 1 + 1 = γ.k := Nat.sub_add_cancel γ.one_le_k
  let i' : Fin (γ.k - 1 + 1) := Fin.cast hK.symm i
  fun z => ∏ r : Fin (γ.k - 1),
    if Fin.cast hK (i'.succAbove r) < i then
      gammaGaussian γ (Fin.cast hK (i'.succAbove r)) j (z.1 r, z.2 r)
    else gammaGaussian γ (Fin.cast hK (i'.succAbove r)) (j - 1) (z.1 r, z.2 r)
end
end Auto


