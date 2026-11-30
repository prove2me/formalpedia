-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.crystalline_lift_of_theorem_c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:49:00.701135+00:00
-- url     : https://prove2.me/submissions/9e73be42-c95c-4561-9d0c-42e065fffde6

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_99.hex_61.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_RamDiscr
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open scoped Pointwise
namespace Formalism.MainNotions.GlobalTheoryTheory
namespace _root_.Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution (D : D7) (sc : Scale) (C0 C : ℝ)
    (h : StandardLattice.Conclusion5 D sc C0 C) (Δ : ℝ) (w : ℕ → D.what₂.Tau → ℝ) (hB : StandardLattice.DataB D sc C0 Δ w)
    (hDu : StandardLattice.FactDuStar D) (hDs : StandardLattice.FactDstar D)
    (hC : C * (sc.L + 1) ≤ 31 / 2 * D.R.m * sc.L) :
    ShortIntervalPrimes.adm9 D sc.x sc.eps := by
  intro u
  have hlow := (h Δ w hB u).1
  obtain ⟨hv, -, -, hmk, -, hg, hΔ, -, -, -, -, -, hw, hwb, hb0, -⟩ := hB
  have hx := sc.one_lt_alt
  have hk : (1 : ℝ) ≤ D.R.k := by
    have := D.R.m_add_three_le_k
    exact_mod_cast (by omega : 1 ≤ D.R.k)
  have hbpos : 0 < sc.b := Real.exp_pos _
  have hXu : Real.log (D.mem u).A.Xu = StandardLattice.logXuD D u := by
    unfold ColumnsAtT.Xu StandardLattice.logXuD StandardLattice.logXu
    rw [Real.log_rpow (div_pos (D.mem u).A.Dstar_pos (by exact_mod_cast (D.mem u).A.duStar_pos)),
      D.Dstar_eq u, hDs, hDu u]
  have hb : ∀ ρ j, j < D.R.m → 4 ≤ StandardLattice.bN D ρ j := by
    intro ρ j
    induction j with
    | zero =>
      intro _
      have h1 := (hb0 ρ).1
      rw [le_div_iff₀ (by linarith)] at h1
      have hΔ' : (1 : ℝ) ≤ Δ := hΔ
      have h4 : (4 : ℝ) ≤ (D.R.k : ℝ) * (4 * Δ) := by nlinarith
      have h5 : (4 : ℝ) * 1 ≤ (D.R.k : ℝ) * (4 * Δ) * sc.x :=
        mul_le_mul h4 hx.le zero_le_one (by linarith)
      linarith
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := (hw ρ j (by omega)).2.1
      have h3 := hwb ρ j hj
      linarith
  have ht1 : 0 ≤ ∑ j ∈ Finset.range D.R.m,
      (1 / (D.R.f : ℝ)) * ∑ ρ, Real.log (w j ρ * D.host.v / Real.pi) := by
    apply Finset.sum_nonneg
    intro j hj
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro ρ _
    apply Real.log_nonneg
    rw [le_div_iff₀ Real.pi_pos]
    have h1 := (hw ρ j (Finset.mem_range.mp hj)).2.1
    have h2 := hb ρ j (Finset.mem_range.mp hj)
    exact mul_le_mul (by linarith) hv Real.pi_pos.le (by linarith)
  have hgi : ∀ i, 8 * sc.L ≤ Real.log (D.host.g i) := by
    intro i
    have h1 := (hg i).1
    have hkb : sc.b ≤ (D.R.k : ℝ) * sc.b := by nlinarith
    have h2 : Real.log (((D.R.k : ℝ) * sc.b) ^ 8) ≤ Real.log (D.host.g i) :=
      Real.log_le_log (pow_pos (mul_pos (by linarith) hbpos) 8) h1
    rw [Real.log_pow] at h2
    have h3 : sc.L ≤ Real.log ((D.R.k : ℝ) * sc.b) := by
      have := Real.log_le_log hbpos hkb
      rwa [show sc.b = Real.exp sc.L from rfl, Real.log_exp] at this
    push_cast at h2
    linarith
  have hLpos : 0 < sc.L := Real.rpow_pos_of_pos (by linarith) _
  have hm0 : 0 ≤ (D.R.m : ℝ) := Nat.cast_nonneg _
  have ht3 : C * (sc.L + (D.R.m : ℝ) ^ 2 * sc.L / D.R.k) ≤ 31 / 2 * D.R.m * sc.L := by
    have h1 : (D.R.m : ℝ) ^ 2 * sc.L / D.R.k ≤ 1 := by
      rw [div_le_one (by linarith)]; exact hmk
    have h0 : 0 ≤ (D.R.m : ℝ) ^ 2 * sc.L / D.R.k := by positivity
    rcases le_total 0 C with hC0 | hC0
    · exact (mul_le_mul_of_nonneg_left (by linarith) hC0).trans hC
    · exact (mul_nonpos_of_nonpos_of_nonneg hC0 (by linarith)).trans (by positivity)
  unfold StandardLattice.lowB at hlow
  rw [Fin.sum_univ_two] at hlow
  rw [hXu]
  have hL : sc.x ^ sc.eps = sc.L := rfl
  rw [hL]
  have hm : 0 ≤ (D.R.m : ℝ) := Nat.cast_nonneg _
  have h6 := mul_le_mul_of_nonneg_left (add_le_add (hgi 0) (hgi 1)) hm
  linarith
end _root_.Formalism.MainNotions.ShortIntervalPrimes
end Formalism.MainNotions.GlobalTheoryTheory
