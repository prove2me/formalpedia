-- Prove2me | solution 1 for Auto.aux_terminalSandwichSeminorm_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:40:07.875855+00:00
-- url     : https://prove2.me/submissions/cb7d6a84-2f84-4aec-8c22-0fd4b37a4fc9

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_f3.hex_6b.Thm_Auto_MemW0_aux_memW0_slice_of_addHaar
public import Theorems.hex_7a.hex_62.Thm_Auto_aux_mToK_finset_sum
public import Theorems.hex_1c.hex_64.Thm_Auto_aux_memW0_finset_sum
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_4a.hex_bf.Thm_Auto_hMultiplier_memDoubleSequence
public import Theorems.hex_cc.hex_0c.Thm_Auto_mToK_memW0
public import Theorems.hex_00.hex_ba.Thm_Auto_mToK_terminalFibreIntegral_general
public import Theorems.hex_b2.hex_94.Thm_Auto_sandwichHMultiplier_terminalIntegral
public import Theorems.hex_20.hex_f8.Thm_Auto_sandwichKernel_memKernelSequence
public import Theorems.hex_bb.hex_a5.Thm_Auto_simplificationOnePrism


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n)
    (γ : GeometricParameters n) (hγ : γ.k = n) (i : Fin γ.k) :
    kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
      (sandwichKernel γ (hMultiplier γ) i) = 0 := by
  rcases γ with ⟨k, hk, hkn, orientation, scales, hscales, hfinite⟩
  dsimp at hγ
  subst k
  let γ : GeometricParameters n :=
    { k := n
      one_le_k := hk
      k_le_n := hkn
      orientation := orientation
      scales := scales
      scales_spaced := hscales
      finite_distance := hfinite }
  change kernelSequenceSeminorm n n γ.one_le_k γ.k_le_n
    (sandwichKernel γ (hMultiplier γ) i) = 0
  unfold kernelSequenceSeminorm
  apply le_antisymm
  · refine iSup_le fun J => ?_
    refine iSup_le fun F => ?_
    let M : Fin J.1 → MKernel γ.k := fun l =>
      sandwichKernel γ (hMultiplier γ) i (l : ℤ)
    have hM (l : Fin J.1) : MemW0 (M l) := by
      exact sandwichKernel_memKernelSequence γ (hMultiplier γ)
        (hMultiplier_memDoubleSequence γ) i (l : ℤ)
    have hsum :
        (fun y : RealVector γ.k × RealVector γ.k =>
          ∑ j ∈ Finset.range J.1, sandwichKernel γ (hMultiplier γ) i (j : ℤ) y) =
        fun y => ∑ l, M l y := by
      funext y
      rw [Finset.sum_fin_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j hj
      simp [M, Finset.mem_range.mp hj]
    have hMsum : MemW0 (fun y : RealVector γ.k × RealVector γ.k => ∑ l, M l y) := by
      apply aux_memW0_finset_sum Finset.univ
      intro l hl
      exact hM l
    have hzero : ∀ z : RealVector γ.k × ℝ,
        ∫ q : ℝ, mToK γ.k γ.one_le_k (fun y => ∑ l, M l y) (z.1, z.2 + q) = 0 := by
      intro z
      rw [aux_mToK_finset_sum γ.k J.1 γ.one_le_k M hM]
      rw [integral_finsetSum]
      · apply Finset.sum_eq_zero
        intro l hl
        have htransport := mToK_terminalFibreIntegral_general γ.one_le_k
          (M l) (hM l) z
        have htransport' :
            (∫ q : ℝ, mToK γ.k γ.one_le_k (M l) (z.1, z.2 + q)) =
              ∫ p : RealVector γ.k, M l (z.1 + p, p) := by
          calc
            (∫ q : ℝ, mToK γ.k γ.one_le_k (M l) (z.1, z.2 + q)) =
                ∫ q : ℝ, mToK γ.k γ.one_le_k (M l) (z.1, z.2 + (-q)) :=
              (integral_neg_eq_self
                (fun q : ℝ => mToK γ.k γ.one_le_k (M l) (z.1, z.2 + q)) volume).symm
            _ = ∫ q : ℝ, mToK γ.k γ.one_le_k (M l) (z.1, z.2 - q) := by
              apply integral_congr_ae
              filter_upwards [] with q
              congr 2
            _ = ∫ p : RealVector γ.k, M l (z.1 + p, p) := htransport
        rw [htransport']
        exact sandwichHMultiplier_terminalIntegral γ i (l : ℤ) z.1
      · intro l hl
        have hK : MemW0 (mToK γ.k γ.one_le_k (M l)) :=
          mToK_memW0 γ.k γ.k γ.one_le_k le_rfl (M l) (hM l)
        have hS : MemW0 (fun s : ℝ => mToK γ.k γ.one_le_k (M l) (z.1, s)) :=
          hK.aux_memW0_slice_of_addHaar z.1
        have hSint : Integrable (fun s : ℝ =>
            mToK γ.k γ.one_le_k (M l) (z.1, s)) :=
          aux_memW0_integrable_of_addHaar hS
        have hshift : MeasurePreserving (fun q : ℝ => z.2 + q) volume volume :=
          measurePreserving_add_left (volume : Measure ℝ) z.2
        simpa [Function.comp_def] using hshift.integrable_comp_of_integrable hSint
    have hprism :
        prismForm n γ.k γ.one_le_k γ.k_le_n (fun y => ∑ l, M l y)
            (fun a z => F.1 a z) = 0 := by
      rw [prismForm]
      exact simplificationOnePrism γ.k hn (mToK γ.k γ.one_le_k (fun y => ∑ l, M l y))
        (mToK_memW0 n γ.k γ.one_le_k γ.k_le_n _ hMsum) hzero F.1 F.2
    rw [hsum]
    rw [hprism]
    norm_num
  · exact bot_le
end Auto
