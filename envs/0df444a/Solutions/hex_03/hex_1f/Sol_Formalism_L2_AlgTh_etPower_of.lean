-- Prove2me | solution 1 for Formalism.L2.AlgTh.etPower_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:05:42.771054+00:00
-- url     : https://prove2.me/submissions/6fef5d8c-a362-4f44-9bdf-b6df7a490096

import Definitions.hex_a8.hex_0c.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementB
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_48.hex_bb.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_EtPower
import Theorems.hex_1d.hex_b1.Thm_Formalism_L2_AlgTh_EtPowerP_transPow
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_75.hex_7b.Thm_Formalism_L2_Th1_E_AnaSys_cc_gT
import Theorems.hex_17.hex_ed.Thm_Formalism_L2_Th1_E_Tor_cc_gT
import Theorems.hex_bd.hex_03.Thm_Formalism_L2_Th1_E_Tor_int_mul_mem
import Theorems.hex_7d.hex_ca.Thm_Formalism_L2_Th1_E_Tor_nsmul_ptOf
import Theorems.hex_d1.hex_e7.Thm_Formalism_L2_Th1_E_analyticSys
import Theorems.hex_74.hex_d4.Thm_Formalism_L2_Th1_E_ptOfAdd
import Theorems.hex_3f.hex_87.Thm_Formalism_L2_Th1_E_ptOfZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.E EtPowerP
open Classical
namespace Formalism.L2.AlgTh
theorem _root_.solution (h : UnitKerInt) : EtPower := by
  intro dK L hsq hd hCM p _ ι hp2 hpd hW α t M hα hαu hαt ht hM hMt
  classical
  have hZ := ptOfZero p L ι
  let π₀ := Tor.piOf p L ι ptOfAdd
  let π := π₀.comp (AddSubgroup.zmultiples t).subtype
  let G : AddSubgroup.zmultiples t → PowerSeries ℂ_[p] := fun s => gT p L ι (s : ℂ)
  have hS : IsTransSys (curveL p L ι) π₀ (gT p L ι) := analyticSys p L ι π₀ (fun _ => rfl)
  have hS' : (∀ s : ℂ, π₀ s = 0 → ∃ ε : ℂ_[p], ‖ε‖ = 1 ∧ gT p L ι s = PowerSeries.C ε * PowerSeries.X) ∧
      (∀ s : ℂ, π₀ s ≠ 0 → PowerSeries.constantCoeff (gT p L ι s) ≠ 0) ∧
      ∀ P Q : ℂ, π₀ Q ≠ 0 →
        PowerSeries.X ^ 2 * (gT p L ι (P + Q) * gT p L ι (P - Q)) =
          PowerSeries.C (PowerSeries.constantCoeff (gT p L ι Q) ^ 2) *
            (PowerSeries.C (px (curveL p L ι) (π₀ Q)) * PowerSeries.X ^ 2 - x2 (curveL p L ι) (π₀ P)) *
            gT p L ι P ^ 2 := hS
  have hGs : IsTransSys (curveL p L ι) π G := by
    refine ⟨fun s hs => hS'.1 s hs, fun s hs => hS'.2.1 s hs, fun P Q hQ => ?_⟩
    have := hS'.2.2 P Q hQ
    simpa [G, π] using this
  have hIs : IntPts (curveL p L ι) π := by
    intro s hs
    obtain ⟨s, j, rfl⟩ := s
    have hs' : ptOf p L ι ((j • t : ℂ)) ≠ 0 := hs
    have hnl : (j • t : ℂ) ∉ L.lattice := fun hm => hs' ((hZ _).2 hm)
    have hαs : α * (j • t : ℂ) ∈ L.lattice := by
      rw [zsmul_eq_mul, mul_left_comm]
      exact Tor.int_mul_mem L j hαt
    exact h dK L hsq hd hCM p ι hp2 hpd hW α (j • t) hα hαu hαs hnl
  have ht0 : ptOf p L ι t ≠ 0 := fun h0 => ht ((hZ t).1 h0)
  have hMt0 : M • π ⟨t, AddSubgroup.mem_zmultiples t⟩ = 0 := by
    change M • ptOf p L ι t = 0
    rw [Tor.nsmul_ptOf p L ι ptOfAdd ptOfZero t M]
    exact (hZ _).2 hMt
  obtain ⟨hn, hV⟩ := transPow (curveL p L ι) hW π G hIs hGs ⟨t, AddSubgroup.mem_zmultiples t⟩ M hM hMt0 ht0
  have hcc : PowerSeries.constantCoeff (G ⟨t, AddSubgroup.mem_zmultiples t⟩) =
      ι (Formalism.L2.Th1.F.opU L t (Formalism.L2.Th1.F.sgStar L) 0) := Tor.cc_gT p L ι t
  rw [hcc] at hn hV
  refine ⟨hn, _, hV, ?_⟩
  have hc0 : ι (Formalism.L2.Th1.F.opU L t (Formalism.L2.Th1.F.sgStar L) 0) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  generalize ι (Formalism.L2.Th1.F.opU L t (Formalism.L2.Th1.F.sgStar L) 0) = c at hc0 ⊢
  change gT p L ι t ^ M = PowerSeries.C (c ^ M) * (PowerSeries.C c⁻¹ * gT p L ι t) ^ M
  rw [mul_pow, ← mul_assoc, ← map_pow PowerSeries.C, ← map_mul, ← mul_pow, mul_inv_cancel₀ hc0, one_pow,
    map_one, one_mul]
end Formalism.L2.AlgTh
