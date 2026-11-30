-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierSz.del_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:16:30.500842+00:00
-- url     : https://prove2.me/submissions/c9058691-e47b-4dde-b28b-f81fafdcc897

import Mathlib
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_de.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupremumAIsMajorant
import Definitions.hex_e5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierSizes
import Theorems.hex_56.hex_4c.Thm_Formalism_L2_SG_Pf_CarrierSz_rpow_ge_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierSz
namespace Formalism.L2.SG.Pf.CarrierSz
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) {C' Cl Cg cb Cu cT CT : ℝ} (h : StandingHypotheses D large₂ C' Cl Cg cb Cu cT CT)
    (hCl : 1 ≤ Cl) : Cl * ((D.R.k : ℝ) * D.R.f) ≤ (D.s.Del : ℝ) := by
  obtain ⟨-, -, hmf, hfk, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hDel, -, -, -, -, -⟩ := h
  have hm := D.R.two_le_m
  have hf16 : 16 ≤ D.R.f := le_trans (by have := Nat.pow_le_pow_left hm 4; norm_num at this ⊢; omega) hmf
  have hk16 : 16 ≤ D.R.k := le_trans hf16 hfk
  have hL : 1 < large₂.sc.L := Real.one_lt_rpow large₂.sc.one_lt_alt large₂.sc.eps_pos
  have hf : (16 : ℝ) ≤ D.R.f := by exact_mod_cast hf16
  have hk : (16 : ℝ) ≤ D.R.k := by exact_mod_cast hk16
  have hkf : (D.R.k : ℝ) * D.R.f ≤ (D.R.k : ℝ) * D.R.f * large₂.sc.L := by
    have : 0 ≤ (D.R.k : ℝ) * D.R.f := by positivity
    nlinarith
  have h3 : (3 : ℝ) ≤ (D.R.k : ℝ) * D.R.f * large₂.sc.L := by nlinarith
  have := rpow_ge_mul h3 hCl
  calc Cl * ((D.R.k : ℝ) * D.R.f) ≤ Cl * ((D.R.k : ℝ) * D.R.f * large₂.sc.L) :=
        mul_le_mul_of_nonneg_left hkf (by linarith)
    _ ≤ ((D.R.k : ℝ) * D.R.f * large₂.sc.L) ^ Cl := this
    _ ≤ (D.s.Del : ℝ) := hDel
end Formalism.L2.SG.Pf.CarrierSz
