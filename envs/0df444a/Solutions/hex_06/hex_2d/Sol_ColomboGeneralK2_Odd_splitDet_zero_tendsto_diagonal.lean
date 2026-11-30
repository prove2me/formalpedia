-- Prove2me | solution 1 for ColomboGeneralK2.Odd.splitDet_zero_tendsto_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:21:44.822138+00:00
-- url     : https://prove2.me/submissions/3f425b1a-504a-466f-80dc-6c01b8202197

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Theorems.hex_c9.hex_f7.Thm_ColomboGeneralK2_Odd_betaColumns_one
import Theorems.hex_0c.hex_4d.Thm_ColomboGeneralK2_Odd_betaColumns_zero
import Theorems.hex_64.hex_71.Thm_ColomboGeneralK2_Odd_betaConstant_one
import Theorems.hex_cd.hex_44.Thm_ColomboGeneralK2_Odd_betaConstant_two
import Theorems.hex_ea.hex_39.Thm_ColomboGeneralK2_Odd_betaConstant_zero
import Theorems.hex_a9.hex_a0.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_one
import Theorems.hex_38.hex_53.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_three
import Theorems.hex_0c.hex_3c.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_two
import Theorems.hex_e1.hex_26.Thm_ColomboGeneralK2_Odd_groupingSign_one
import Theorems.hex_07.hex_07.Thm_ColomboGeneralK2_Odd_groupingSign_three
import Theorems.hex_76.hex_a2.Thm_ColomboGeneralK2_Odd_groupingSign_two
import Theorems.hex_04.hex_16.Thm_ColomboGeneralK2_Odd_pairWedge_betaColumns
import Theorems.hex_62.hex_8c.Thm_ColomboGeneralK2_Odd_splitDet_self
import Theorems.hex_2f.hex_47.Thm_ColomboGeneralK2_Odd_splitMatrix_self
import Theorems.hex_7a.hex_30.Thm_ColomboGeneralK2_Odd_truncPow_of_nonpos
import Theorems.hex_f4.hex_3f.Thm_ColomboGeneralK2_Odd_truncPow_of_pos
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_7b.hex_5a.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det_one
import Theorems.hex_1d.hex_00.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det_three
import Theorems.hex_c9.hex_51.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det_two
import Theorems.hex_ce.hex_a2.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_left
import Theorems.hex_bf.hex_bd.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_right
import Theorems.hex_a5.hex_86.Thm_ColomboGeneralK2_pairColumnEquiv_left_val
import Theorems.hex_9c.hex_81.Thm_ColomboGeneralK2_pairColumnEquiv_right_val
import Theorems.hex_76.hex_79.Thm_ColomboGeneralK2_perfectShufflePerm_grouped_left
import Theorems.hex_72.hex_10.Thm_ColomboGeneralK2_perfectShufflePerm_grouped_right
import Theorems.hex_77.hex_5e.Thm_ColomboGeneralK2_perfectShufflePerm_sign_one
import Theorems.hex_87.hex_43.Thm_ColomboGeneralK2_perfectShufflePerm_sign_three
import Theorems.hex_c9.hex_67.Thm_ColomboGeneralK2_perfectShufflePerm_sign_two
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
import Theorems.hex_ec.hex_eb.Thm_ColomboGeneralK2_sumSideEquiv_inl
import Theorems.hex_9b.hex_41.Thm_ColomboGeneralK2_sumSideEquiv_inr
attribute [local simp] ColomboGeneralK2.Odd.betaColumns_one
attribute [local simp] ColomboGeneralK2.Odd.betaColumns_zero
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_one
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_two
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_zero
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_one
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_three
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_two
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_one
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_three
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_two
attribute [local simp] ColomboGeneralK2.Odd.pairWedge_betaColumns
attribute [local simp] ColomboGeneralK2.Odd.splitDet_self
attribute [local simp] ColomboGeneralK2.Odd.splitMatrix_self
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_nonpos
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_pos
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_det_one
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_det_three
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_det_two
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_left
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_right
attribute [local simp] ColomboGeneralK2.pairColumnEquiv_left_val
attribute [local simp] ColomboGeneralK2.pairColumnEquiv_right_val
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_grouped_left
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_grouped_right
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_sign_one
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_sign_three
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_sign_two
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.sumSideEquiv_inl
attribute [local simp] ColomboGeneralK2.sumSideEquiv_inr



set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open Filter
open scoped BigOperators Topology
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (x : Fin (2 * m) → Real)
    (t : Fin m → Real) :
    Tendsto
      (fun ε : Real => splitDet 0 x t (fun q => t q + ε))
      (𝓝[>] 0) (𝓝 (splitDet 0 x t t)) := by
  have hright (i : Fin (2 * m)) (q : Fin m) :
      ∀ᶠ ε : Real in 𝓝[>] 0,
        rightKernel 0 x (t q + ε) i = rightKernel 0 x (t q) i := by
    rcases lt_or_ge (t q) (x i) with htx | hxt
    · have hmem : Set.Iio (x i - t q) ∈ 𝓝[>] (0 : Real) :=
        Filter.Eventually.filter_mono
          (show 𝓝[>] (0 : Real) ≤ 𝓝 0 from nhdsWithin_le_nhds)
          (Iio_mem_nhds (sub_pos.mpr htx))
      filter_upwards [hmem] with ε hε
      change ε < x i - t q at hε
      simp only [rightKernel]
      rw [truncPow_of_pos (by linarith), truncPow_of_pos (by linarith)]
      simp
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      change 0 < ε at hε
      simp only [rightKernel]
      rw [truncPow_of_nonpos (by linarith),
        truncPow_of_nonpos (by linarith)]
  have hall : ∀ᶠ ε : Real in 𝓝[>] 0,
      ∀ i : Fin (2 * m), ∀ q : Fin m,
        rightKernel 0 x (t q + ε) i = rightKernel 0 x (t q) i := by
    simpa using
      ((Filter.eventually_all_finset (l := 𝓝[>] (0 : Real))
        (p := fun z ε =>
          rightKernel 0 x (t z.2 + ε) z.1 = rightKernel 0 x (t z.2) z.1)
        (Finset.univ : Finset (Fin (2 * m) × Fin m))).mpr
        (by rintro ⟨i, q⟩ _; exact hright i q))
  have hmat : ∀ᶠ ε : Real in 𝓝[>] 0,
      splitMatrix 0 x t (fun q => t q + ε) =
        splitMatrix 0 x t t := by
    filter_upwards [hall] with ε hε
    ext i col
    cases hcol : (groupedColumnEquiv m).symm col with
    | inl q =>
        simp [splitMatrix, hcol]
    | inr q =>
        simpa [splitMatrix, hcol] using hε i q
  have hdet : ∀ᶠ ε : Real in 𝓝[>] 0,
      splitDet 0 x t (fun q => t q + ε) = splitDet 0 x t t := by
    filter_upwards [hmat] with ε hε
    simpa [splitDet] using congrArg Matrix.det hε
  exact Filter.Tendsto.congr'
    (by
      filter_upwards [hdet] with ε hε
      exact hε.symm)
    tendsto_const_nhds
end ColomboGeneralK2.Odd
