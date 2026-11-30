-- Prove2me | solution 1 for GlobalTheory.LieDisc.traceHom_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:50:52.568288+00:00
-- url     : https://prove2.me/submissions/0a73f95c-fc1c-476f-a29e-2dd73ed55c48

import Mathlib
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
import Definitions.hex_34.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdjointPropertiesStatement
import Definitions.hex_4c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdjointMemEndLatticeStatement
import Definitions.hex_39.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndLatticeTraceIntegralStatement
import Definitions.hex_5d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemEndLatticeOfTraceDualStatement
import Definitions.hex_77.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEndLatticeTraceOneStatement
import Definitions.hex_61.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfTraceIntegralUnramifiedStatement
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralTraceOneUnramifiedStatement
import Definitions.hex_21.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImaginaryLatticeScalingIndexStatement
import Definitions.hex_70.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeDualIndex
import Theorems.hex_74.hex_92.Thm_GlobalTheory_LieDisc_hAdj_sub
import Theorems.hex_22.hex_cf.Thm_GlobalTheory_LieDisc_smul_mem_endLat
import Theorems.hex_99.hex_51.Thm_GlobalTheory_T_exists_end_lattice_trace_one
import Theorems.hex_81.hex_a5.Thm_GlobalTheory_T_exists_integral_trace_one_unramified
import Theorems.hex_df.hex_0b.Thm_GlobalTheory_T_hermitian_adjoint_mem_end_lattice
import Theorems.hex_55.hex_e1.Thm_GlobalTheory_T_hermitian_adjoint_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieDisc
open NumberField Matrix GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.LieDisc
theorem _root_.solution (hr : r ≠ 0) (hU : Unr E) {G : Matrix (Fin r) (Fin r) E} {Λ : Submodule (𝓞 E) (Fin r → E)}
    (hS : SelfDualLat G Λ) {b : E} (hb : b ∈ imLat E) : ∃ Z ∈ skewLat G Λ, Z.trace = b := by
  obtain ⟨-, -, -, -, -, h6, h7, h8⟩ := GlobalTheory.T.hermitian_adjoint_properties E r G hS.1 hS.2.1
  obtain ⟨Z₁, hZ₁, hZ₁1⟩ := GlobalTheory.T.exists_end_lattice_trace_one E r G Λ (Nat.one_le_iff_ne_zero.2 hr) hS
  obtain ⟨t, ht, ht1⟩ := GlobalTheory.T.exists_integral_trace_one_unramified E hU
  have hbt : IsIntegral ℤ (b * t) := hb.1.mul ht
  refine ⟨(b * t) • Z₁ - hAdj G ((b * t) • Z₁), ⟨?_, ?_⟩, ?_⟩
  · rw [h8, hAdj_sub hS.1 hS.2.1, h6, neg_sub]
  · exact (endLat Λ).sub_mem (smul_mem_endLat hbt hZ₁) (GlobalTheory.T.hermitian_adjoint_mem_end_lattice E r G Λ _ hS (smul_mem_endLat hbt hZ₁))
  · rw [trace_sub, h7, trace_smul, hZ₁1, smul_eq_mul, mul_one]
    have hb2 := hb.2
    simp only [cc, map_mul] at hb2 ⊢
    rw [hb2]
    have e2 : IsCMField.complexConj E t = 1 - t := by
      have := ht1; simp only [cc] at this; rw [← this]; ring
    rw [e2]; ring
end GlobalTheory.LieDisc
