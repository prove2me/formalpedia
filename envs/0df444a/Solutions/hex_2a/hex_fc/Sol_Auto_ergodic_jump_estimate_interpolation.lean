-- Prove2me | solution 1 for Auto.ergodic_jump_estimate_interpolation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:25:01.733409+00:00
-- url     : https://prove2.me/submissions/1423d8ed-fee2-4cad-b31a-6fd50beef846

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_5c.hex_8d.Thm_Auto_eLpNorm_complexComponent_le
public import Theorems.hex_97.hex_d3.Thm_Auto_ergodicJumpEnergy_complexification_le
public import Theorems.hex_19.hex_28.Thm_Auto_one_le_jumpGrowth
public import Theorems.hex_8e.hex_e3.Thm_Auto_aux_interpolated_real_variable_estimate_real
public import Theorems.hex_9e.hex_ed.Thm_Auto_aux_exponents_strictly_between_one_and_top
public import Theorems.hex_62.hex_20.Thm_Auto_aux_realErgodicJump_memLp_of_energy_le
public import Theorems.hex_8f.hex_86.Thm_Auto_aux_complexComponent_memLp_pi
public import Theorems.hex_7f.hex_e0.Thm_Auto_calderon_transference_external
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → ℝ≥0∞) (hp : ∀ i, 1 ≤ p i)
    (hsum : (∑ i, ((p i)⁻¹).toReal) = 1 / 2)
    (hlower : ∀ I : Finset (Fin n), I.Nonempty →
      (2 : ℝ) ^ I.card / (2 : ℝ) ^ (n + 1) ≤ ∑ i ∈ I, ((p i)⁻¹).toReal)
    (X : Type u) [MeasurableSpace X] (μ : Measure X)
    (S : aux_ErgodicSystem X μ n) (J : ℕ) (hJ : 0 < J)
    (N : Fin (J + 1) → ℕ) (hN : StrictMono N) (hNpos : ∀ j, 0 < N j)
    (f : Fin n → X → ℂ) (hf : ∀ i, MemLp (f i) (p i) μ) :
    aux_ergodicJumpEnergy S N f ≤
      ENNReal.ofReal (C_ergodic_jump_estimate_interpolation n p) *
        ENNReal.ofReal (jumpGrowth n J) *
          ∏ i, eLpNorm (f i) (p i) μ ^ 2 := by
  have hp' := aux_exponents_strictly_between_one_and_top p hp hsum hlower
  have hC : 0 < C_interpolated_real_variable_estimate n := by
    unfold C_interpolated_real_variable_estimate
    positivity
  have hreal : aux_realVariableJumpBound p
      (C_interpolated_real_variable_estimate n) (jumpGrowth n) := by
    intro K hK t ht htpos g hg
    exact aux_interpolated_real_variable_estimate_real hn p hp hsum hlower
      K hK t ht htpos g hg
  have htransfer := (calderon_transference_external.{u} hn p hp' hsum
    (C_interpolated_real_variable_estimate n) hC).2 (jumpGrowth n)
      (fun K hK ↦ one_le_jumpGrowth hn hK) hreal
  let K : ℝ := C_calderon_transference_external n *
    C_interpolated_real_variable_estimate n
  have hBtop :
      ENNReal.ofReal K * ENNReal.ofReal (jumpGrowth n J) *
        ∏ i, eLpNorm (f i) (p i) μ ^ 2 ≠ ∞ := by
    apply ENNReal.mul_ne_top
    · apply ENNReal.mul_ne_top <;> exact ENNReal.ofReal_ne_top
    · apply ENNReal.prod_ne_top
      intro i _
      exact ENNReal.pow_ne_top (hf i).eLpNorm_ne_top
  have hcomponentNorm : ∀ ε : Fin n → Fin 2,
      (∏ i, eLpNorm (complexComponent ε f i) (p i) μ ^ 2) ≤
        ∏ i, eLpNorm (f i) (p i) μ ^ 2 := by
    intro ε
    apply Finset.prod_le_prod'
    intro i _
    exact ENNReal.pow_le_pow_left (eLpNorm_complexComponent_le ε f (p i) i)
  have hrealComponent : ∀ ε : Fin n → Fin 2,
      aux_realErgodicJumpEnergy S N (complexComponent ε f) ≤
        ENNReal.ofReal K * ENNReal.ofReal (jumpGrowth n J) *
          ∏ i, eLpNorm (f i) (p i) μ ^ 2 := by
    intro ε
    calc
      aux_realErgodicJumpEnergy S N (complexComponent ε f) ≤
          ENNReal.ofReal K * ENNReal.ofReal (jumpGrowth n J) *
            ∏ i, eLpNorm (complexComponent ε f i) (p i) μ ^ 2 := by
        exact htransfer X μ S J hJ N hN hNpos (complexComponent ε f)
          (fun i ↦ aux_complexComponent_memLp_pi ε f p hf i)
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal (jumpGrowth n J) *
          ∏ i, eLpNorm (f i) (p i) μ ^ 2 := by
        exact mul_le_mul_of_nonneg_left (hcomponentNorm ε) bot_le
  have hcomponentJumpMemLp : ∀ ε : Fin n → Fin 2, ∀ j : Fin J,
      MemLp (fun x ↦ aux_realErgodicAverage S (N j.succ) (complexComponent ε f) x -
        aux_realErgodicAverage S (N j.castSucc) (complexComponent ε f) x) 2 μ := by
    intro ε j
    exact aux_realErgodicJump_memLp_of_energy_le S N (complexComponent ε f)
      (fun i ↦ (aux_complexComponent_memLp_pi ε f p hf i).aestronglyMeasurable)
      j _ hBtop (hrealComponent ε)
  have hcomplex := ergodicJumpEnergy_complexification_le S N f
    (ENNReal.ofReal K * ENNReal.ofReal (jumpGrowth n J) *
      ∏ i, eLpNorm (f i) (p i) μ ^ 2) hcomponentJumpMemLp hrealComponent
  simpa [K, C_ergodic_jump_estimate_interpolation, ENNReal.ofReal_mul, mul_assoc] using hcomplex
end Auto
