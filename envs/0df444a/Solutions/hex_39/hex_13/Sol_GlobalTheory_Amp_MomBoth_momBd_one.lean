-- Prove2me | solution 1 for GlobalTheory.Amp.MomBoth.momBd_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:47:11.206551+00:00
-- url     : https://prove2.me/submissions/095ef448-d5a1-4cb9-86a4-8590d2e026c5

import Mathlib
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_1c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantMomentBoundBothSides
import Theorems.hex_38.hex_0d.Thm_GlobalTheory_Amp_MomBoth_one_le_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.MomBoth
namespace GlobalTheory.Amp.MomBoth
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Cn C1 CMo : ℝ) (hm : 4 ≤ D.R.m)
    (hM : MomIn D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 25 CMo) (hZ : HypZ D large₂ C' Cl Cg cb Cu cT CT C0)
    (τ : D.what₂.Tau) (w w' : D.what₂.Word) (hT : HypTT D w w') (θ : ℝ) (hθ : normWin D large₂ C1 θ)
    (W : LocW D.R.k D.R.rS) (hW : GoodW D τ w w' θ W) (lam' : Fin (2 * D.R.rS + D.R.k + 1) → ℝ)
    (hl : l1dist lam' (lamD D τ) ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3) (S : LocS W) (hS : GoodS D lam' S) :
    MomBd W.z W.νS S.Φ (24 * D.R.rS ^ 3 + 1) (large₂.sc.b ^ (max CMo 0 * D.R.m)) := by
  intro a
  have hr : 1 ≤ D.R.rS := by unfold Ranks.rS; omega
  have hr3 : (1 : ℝ) ≤ (D.R.rS : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hr)
  have hb := one_le_b large₂.sc
  have h := hM hZ τ w w' hT θ hθ W hW lam' hl S hS a (24 * D.R.rS ^ 3 + 1) (by push_cast; linarith)
  refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  refine Real.rpow_le_rpow_of_exponent_le hb ?_
  have h1 : CMo ≤ max CMo 0 := le_max_left _ _
  have h2 : (0 : ℝ) ≤ (D.R.m : ℝ) * ((24 * D.R.rS ^ 3 + 1 : ℕ) : ℝ) := by positivity
  have h3 := mul_le_mul_of_nonneg_right h1 h2
  rw [Nat.cast_mul 2, Nat.cast_ofNat]
  nlinarith
end GlobalTheory.Amp.MomBoth
