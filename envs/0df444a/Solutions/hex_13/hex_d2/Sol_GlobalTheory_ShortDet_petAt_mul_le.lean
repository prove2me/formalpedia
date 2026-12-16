-- Prove2me | solution 1 for GlobalTheory.ShortDet.petAt_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:28:35.715687+00:00
-- url     : https://prove2.me/submissions/f37aa540-49a9-4b12-9334-40f425a4e9d4

import Mathlib
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_f4.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsSupLatticeSplitOverComponents
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_b5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_OneMemSecAndSecInfEqBot
import Definitions.hex_9a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HostGeneratorPowFourTraceNormModEight
import Definitions.hex_c5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardLeOfDetEqZero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d8.hex_ae.Thm_GlobalTheory_AllWt_homN_mul
import Theorems.hex_e2.hex_8d.Thm_GlobalTheory_AllWt_homN_nonneg
import Theorems.hex_5e.hex_36.Thm_GlobalTheory_AllWt_muPart_univ
import Theorems.hex_a4.hex_1a.Thm_GlobalTheory_AllWt_muPart_univ_le
import Theorems.hex_6b.hex_d4.Thm_GlobalTheory_AllWt_petAt_eq
import Theorems.hex_af.hex_5a.Thm_GlobalTheory_AllWt_petE_ne_top
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ShortDet
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.LevDesc GlobalTheory.CompHS
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut LevelMod)
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
  {c : Coeff l} {r : ℕ}
variable {σ : c.F →+* ℂ} (U : Unf Xo c σ r) (x : ℝ)
namespace GlobalTheory.ShortDet
theorem _root_.solution (V : HSp D) (dict : GA D V → Σ k, Frame (U.X k).Ψ r) (hd : ∀ g, (dict g).2 ∈ (U.X (dict g).1).dom)
    {G G₀ : WTZ D.host.E} (hG : Even G.2) (hG₀ : Even G₀.2) {f u : Rul Xo c} (hf : rdU U f ∈ holSub U.X (modelWt U G))
    {B : ℝ} (hB : 0 ≤ B) (hu : ∀ z, homN U x G₀ u z ≤ B) :
    petAt U x V dict (muQ1 V) (G + G₀) (f * u) ≤ B * petAt U x V dict (muQ1 V) G f := by
  have hfin : eLpNorm (fun q : AutQ V => homN U x G f (dict q.out)) 2 (muQ1 V) ≠ ⊤ := by
    have : (fun q : AutQ V => homN U x G f (dict q.out)) =
      lieFacZ Dw x G • fun q : AutQ V => ptN (modelWt U G) (rdU U f) (dict q.out) := rfl
    rw [this, eLpNorm_const_smul]
    exact ENNReal.mul_ne_top enorm_ne_top
      (petE_ne_top V dict _ (muPart_univ V dict ▸ muPart_univ_le V dict Set.univ) hd hf)
  rw [petAt_eq, petAt_eq, ← ENNReal.toReal_ofReal hB, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Filter.Eventually.of_forall fun q => ?_) 2)
  rw [Real.norm_of_nonneg (homN_nonneg _ _ _ _ _), Real.norm_of_nonneg (homN_nonneg _ _ _ _ _),
    homN_mul U x hG hG₀ _ _ _ (hd _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hu _) (homN_nonneg _ _ _ _ _)
end GlobalTheory.ShortDet
