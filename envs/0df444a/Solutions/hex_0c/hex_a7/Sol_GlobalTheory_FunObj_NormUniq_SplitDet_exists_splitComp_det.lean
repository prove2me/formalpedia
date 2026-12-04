-- Prove2me | solution 1 for GlobalTheory.FunObj.NormUniq.SplitDet.exists_splitComp_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:04:56.240138+00:00
-- url     : https://prove2.me/submissions/674a6325-c975-4d20-a0c6-73156f811564

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_c6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpanRationalTranslatesVacuum
import Definitions.hex_a3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyAt0Smul
import Definitions.hex_28.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionRationalTranslateMemStatement
import Definitions.hex_96.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMovesOfSelfDual
import Definitions.hex_da.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddnessConditionHolds
import Definitions.hex_2a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruentOneDetSubOneMemIdealMulConj
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitCompDet
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_38.hex_05.Thm_GlobalTheory_FinWeil_GamAlg_sgA_sgA
import Theorems.hex_64.hex_03.Thm_GlobalTheory_FunObj_StdDatum_DetCong_det_sub_one_mem_hatId_of
import Theorems.hex_1d.hex_db.Thm_GlobalTheory_FunObj_StdDatum_DetCong_sgA_mem_hatId
import Theorems.hex_de.hex_ae.Thm_GlobalTheory_FunObj_StdDatum_mul_mem_hatId
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_ac.hex_e5.Thm_GlobalTheory_NormSum_UnramHecke_sgA_mem
import Theorems.hex_89.hex_d0.Thm_GlobalTheory_NormSum_UnramHecke_sgA_sgA
import Theorems.hex_ae.hex_fc.Thm_GlobalTheory_NormSum_VacMove_det_int
import Theorems.hex_7c.hex_ba.Thm_GlobalTheory_NormSum_VacMove_det_norm
import Theorems.hex_ed.hex_5c.Thm_GlobalTheory_NormSum_VacMove_exists_half_idem
import Theorems.hex_33.hex_1f.Thm_GlobalTheory_NormSum_VacMove_sgA_mem
import Theorems.hex_e2.hex_b6.Thm_GlobalTheory_NormSum_VacMove_sgA_sgA
import Theorems.hex_c3.hex_e3.Thm_GlobalTheory_NormSum_VacMove_zeroAt_mul
import Theorems.hex_fe.hex_77.Thm_GlobalTheory_NormSum_mem_intG
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_79.hex_92.Thm_GlobalTheory_Published_Landherr_det_norm
import Theorems.hex_5d.hex_98.Thm_GlobalTheory_RatEqui_det_norm
import Theorems.hex_98.hex_79.Thm_GlobalTheory_SplitCharacter_eq_zero_of_zeroAt
import Theorems.hex_1b.hex_ac.Thm_GlobalTheory_SplitCharacter_zeroAt_det
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_99.hex_8d.Thm_GlobalTheory_VacuumScalar_eq_zero_of_zeroAt
import Theorems.hex_19.hex_67.Thm_GlobalTheory_VacuumScalar_zeroAt_det
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField Polynomial
open scoped Pointwise nonZeroDivisors
open Formalism.L2.Host (HChar embTau)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.NormUniq GlobalTheory.FunObj.NormUniq.SplitDet
namespace GlobalTheory.FunObj.NormUniq.SplitDet
theorem _root_.solution : ∀ {D : D7} {N : ℕ} {𝔪 : Ideal (𝓞 D.host.E)} {k : GA D N}, k ∈ intG D N → CongOne D 𝔪 k →
    SuppSplit D (k : GL (Fin N) (AE D)) → ∃ x : (AE D)ˣ, IntU D x ∧
      (∀ q : ℕ, q.Prime → InertQ D q → ZeroAt D q ((x : AE D) - 1)) ∧
      x = Matrix.GeneralLinearGroup.det (k : GL (Fin N) (AE D)) * sgU D x ∧
      (x : AE D) - 1 ∈ hatId D 𝔪 ∧ (x : AE D) - 1 ∈ hatId D (D.host.conj • 𝔪) := by
  intro D N 𝔪 k hk hc hs
  have hint := (mem_intG k).1 hk
  have huO : ((Matrix.GeneralLinearGroup.det (k : GL (Fin N) (AE D)) : (AE D)ˣ) : AE D) ∈ OhE D :=
    VacMove.det_int D _ hint
  have hn := VacMove.det_norm D k
  have hm1 : ((Matrix.GeneralLinearGroup.det (k : GL (Fin N) (AE D)) : (AE D)ˣ) : AE D) - 1 ∈ hatId D 𝔪 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    exact GlobalTheory.FunObj.StdDatum.DetCong.det_sub_one_mem_hatId_of _ (fun i j => (hint i j).1) hc
  have hz : ∀ q : ℕ, q.Prime → InertQ D q →
      ZeroAt D q (((Matrix.GeneralLinearGroup.det (k : GL (Fin N) (AE D)) : (AE D)ˣ) : AE D) - 1) :=
    fun q hq hi => GlobalTheory.VacuumScalar.zeroAt_det hq (hs q hq hi)
  set U := Matrix.GeneralLinearGroup.det (k : GL (Fin N) (AE D)) with hU
  set u : AE D := (U : AE D) with hu
  have hm2 : u - 1 ∈ hatId D (D.host.conj • 𝔪) := by
    have e : u - 1 = -(u * sgA D (u - 1)) := by
      rw [map_sub, map_one, mul_sub, hn]; ring
    rw [e]
    exact neg_mem (GlobalTheory.FunObj.StdDatum.mul_mem_hatId huO (GlobalTheory.FunObj.StdDatum.DetCong.sgA_mem_hatId hm1))
  obtain ⟨ε, hε, h1, h2, h3⟩ := VacMove.exists_half_idem D
  have h1' : sgA D ε * sgA D ε = sgA D ε := by rw [← map_mul, h1]
  have hεε : sgA D (sgA D ε) = ε := VacMove.sgA_sgA D ε
  set η := sgA D ε with hη
  set v := sgA D u with hv
  have hx : ((1 - η) + η * u) * ((1 - η) + η * v) = 1 := by
    linear_combination (1 - u - v + u * v) * h1' + η * hn
  let x : (AE D)ˣ := ⟨_, _, hx, by rw [mul_comm, hx]⟩
  have hxv : (x : AE D) = (1 - η) + η * u := rfl
  have hx1 : (x : AE D) - 1 = η * (u - 1) := by rw [hxv]; ring
  have hηO : η ∈ OhE D := VacMove.sgA_mem D hε
  have h0 : (1 - u) * (1 - (ε + η)) = 0 := by
    refine GlobalTheory.VacuumScalar.eq_zero_of_zeroAt _ fun q hq => ?_
    by_cases hi : InertQ D q
    · convert VacMove.zeroAt_mul D hq (hz q hq hi) (-(1 - (ε + η))) using 1
      ring
    · convert VacMove.zeroAt_mul D hq ((h3 q hq).2 hi) (1 - u) using 1
      ring
  refine ⟨x, ⟨?_, ?_⟩, fun q hq hi => ?_, ?_, ?_, ?_⟩
  · rw [hxv]; exact add_mem (sub_mem (one_mem _) hηO) (mul_mem hηO huO)
  · change (1 - η) + η * v ∈ OhE D
    exact add_mem (sub_mem (one_mem _) hηO) (mul_mem hηO (VacMove.sgA_mem D huO))
  · convert VacMove.zeroAt_mul D hq ((h3 q hq).1 hi) (η * (u - 1)) using 1
    rw [hx1]
    linear_combination (-(u - 1)) * h2 + (-(u - 1)) * h1'
  · ext
    change (1 - η) + η * u = u * sgA D ((1 - η) + η * u)
    rw [map_add, map_mul, map_sub, map_one, hεε]
    linear_combination h0 - ε * hn
  · rw [hx1]; exact GlobalTheory.FunObj.StdDatum.mul_mem_hatId hηO hm1
  · rw [hx1]; exact GlobalTheory.FunObj.StdDatum.mul_mem_hatId hηO hm2
end GlobalTheory.FunObj.NormUniq.SplitDet
