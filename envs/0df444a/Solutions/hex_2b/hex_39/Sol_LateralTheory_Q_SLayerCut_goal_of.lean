-- Prove2me | solution 1 for LateralTheory.Q.SLayerCut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:06.997482+00:00
-- url     : https://prove2.me/submissions/07a9a870-9855-44c5-b287-769e7bcaa0ff

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_6b.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_ExistsDescends
import Definitions.hex_2c.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Rootdeg
import Definitions.hex_94.hex_52.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SLayerCut
import Theorems.hex_6d.hex_0e.Thm_LateralTheory_Q_SLayerCut_disc_cyc
import Theorems.hex_ba.hex_0e.Thm_LateralTheory_Q_SLayerCut_sha_le
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_17.hex_7d.Thm_UpperTheory_V_Kum_fnCyc
import Theorems.hex_90.hex_a5.Thm_UpperTheory_V_Tower_layerUniq
import Theorems.hex_00.hex_2f.Thm_UpperTheory_V_Tower_muQ
import Theorems.hex_43.hex_90.Thm_UpperTheory_V_Win_rootdeg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Polynomial UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Tower
open LateralTheory LateralTheory.Q LateralTheory.Q.SLayerCut
namespace LateralTheory.Q.SLayerCut
theorem _root_.solution : UpperTheory.V.ZK.SLayer := by
  intro L _ _ l E hl hμ hE
  have hp : l.Prime := hl.out
  let Ω := AlgebraicClosure L
  let m := Nat.clog l (4 * E + 4)
  have hm1 : 4 * E + 4 ≤ l ^ m := Nat.le_pow_clog hp.one_lt _
  have hm2 : l ^ m ≤ l * (4 * E + 4) := by
    have h1 := Nat.pow_pred_clog_lt_self hp.one_lt (x := 4 * E + 4) (by omega)
    have h2 : 0 < m := Nat.clog_pos hp.one_lt (by omega)
    calc l ^ m = l * l ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel h2]
      _ ≤ _ := Nat.mul_le_mul_left _ h1.le
  have hLay := (layerUniq L Ω l hμ).1 m
  have hcyc := (Kum.fnCyc L Ω l (cZero l L + m)).1
  let L' : Type := layF l L Ω m
  have hμ' : HasMuQ l L' := by
    obtain ⟨ζ, hζ⟩ := hμ
    exact ⟨_, hζ.map_of_injective (algebraMap L L').injective⟩
  obtain ⟨q1, -, q3, q4, -⟩ := muQ L' (AlgebraicClosure L') l
  have htc : IsTotallyComplex L' := (q4 hμ').1
  have hq := q3.1 hμ'
  have hle : cZero l L + m ≤ cZero l L' :=
    (q1 _).1 (hcyc.exists_isPrimitiveRoot (Set.mem_singleton _) (pow_ne_zero _ hp.ne_zero))
  have hdeg : Module.finrank L L' = l ^ m := hLay.2
  have hfin : Module.finrank ℚ L' = l ^ m * Module.finrank ℚ L := by
    rw [← Module.finrank_mul_finrank ℚ L L', hdeg, mul_comm]
  have hpos : 0 < Module.finrank ℚ L := Module.finrank_pos
  have hln : l ≤ Module.finrank ℚ L + 1 := by
    by_cases h2 : l = 2
    · omega
    · obtain ⟨z, hz⟩ := hμ
      rw [if_neg h2] at hz
      have h1 := IsPrimitiveRoot.lcm_totient_le_finrank (K := ℚ) hz hz
        (Polynomial.cyclotomic.irreducible_rat (by rw [Nat.lcm_self]; exact hp.pos))
      rw [Nat.lcm_self, Nat.totient_prime hp] at h1
      omega
  have hpw : l ^ (cZero l L + m) ≤ l ^ cZero l L' := Nat.pow_le_pow_right hp.pos hle
  have hpm : l ^ m ≤ l ^ (cZero l L + m) := Nat.pow_le_pow_right hp.pos (by omega)
  refine ⟨L', inferInstance, inferInstance, cZero l L', l ^ m, htc, ⟨?_, fun h2 => ?_, (q1 _).2 le_rfl, fun h => ?_⟩,
    by omega, ?_, hfin, hm2.trans (Nat.mul_le_mul_right _ hln), Win.rootdeg L' l _ hp ((q1 _).2 le_rfl), ?_,
    sha_le L L' l E m hμ hE hLay⟩
  · unfold Base.qExp at hq
    split_ifs at hq <;> omega
  · unfold Base.qExp at hq
    rwa [if_pos h2] at hq
  · have := (q1 _).1 h
    omega
  · have h1 := IsTotallyComplex.finrank L'
    have h2 : l ^ m ≤ l ^ m * Module.finrank ℚ L := Nat.le_mul_of_pos_right _ hpos
    omega
  · have h1 := disc_cyc L L' (l ^ (cZero l L + m)) (pow_ne_zero _ hp.ne_zero) (hc := hcyc)
    rw [hdeg] at h1
    exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpw _))
end LateralTheory.Q.SLayerCut
