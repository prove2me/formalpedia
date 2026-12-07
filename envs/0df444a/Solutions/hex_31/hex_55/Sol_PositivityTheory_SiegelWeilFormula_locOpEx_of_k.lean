-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.locOpEx_of_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:37:04.438192+00:00
-- url     : https://prove2.me/submissions/fbc197e3-3f9a-4f1c-8b23-67c9c6f0fc2a

import Definitions.hex_ed.hex_44.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_Assemble
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Definitions.hex_64.hex_db.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocopCore
import Definitions.hex_c6.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocopPlumb
import Definitions.hex_50.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocopAway
import Definitions.hex_ec.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocopStepW
import Definitions.hex_f9.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocopStepNM
import Definitions.hex_b0.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocopRel
import Definitions.hex_d3.hex_62.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocopAssemble
import Theorems.hex_9c.hex_3e.Thm_PositivityTheory_SiegelWeilFormula_RD_k_ok_of_conj
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_4d.hex_5f.Thm_GlobalTheory_EtaProduct_decomp
import Theorems.hex_83.hex_50.Thm_GlobalTheory_FinLatHeis_decomp
import Theorems.hex_98.hex_6b.Thm_GlobalTheory_IdemModTwo_SplitAt_decomp
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_LGrp_LeviDatum_decomp
import Theorems.hex_13.hex_ad.Thm_GlobalTheory_UnitarySwap_SelfDual_decomp
import Theorems.hex_28.hex_7e.Thm_P2M_PositivityTheory_SiegelWeilFormula_RD_k_nbar_conj__411dd4fa7b7c
import Theorems.hex_3c.hex_6a.Thm_P2M_PositivityTheory_SiegelWeilFormula_RD_nbar_conj__9aa155aa8a18
import Theorems.hex_9a.hex_c2.Thm_P2M_PositivityTheory_SiegelWeilFormula_herm_smul_one__bf1e1fd8fa55
import Theorems.hex_88.hex_03.Thm_PositivityTheory_Rg_Sw_Glob_decomp
import Theorems.hex_3b.hex_eb.Thm_PositivityTheory_SiegelWeilFormula_RD_isLocOp_of_ok
import Theorems.hex_aa.hex_06.Thm_PositivityTheory_SiegelWeilFormula_RD_k_isLocOp_of_ok
import Theorems.hex_ec.hex_6a.Thm_PositivityTheory_SiegelWeilFormula_RD_k_ok_mul
import Theorems.hex_af.hex_06.Thm_PositivityTheory_SiegelWeilFormula_RD_k_ok_of_step
import Theorems.hex_1d.hex_fc.Thm_PositivityTheory_SiegelWeilFormula_RD_k_stepM
import Theorems.hex_36.hex_fa.Thm_PositivityTheory_SiegelWeilFormula_RD_k_stepN
import Theorems.hex_e8.hex_10.Thm_PositivityTheory_SiegelWeilFormula_RD_k_stepW
import Theorems.hex_0e.hex_60.Thm_PositivityTheory_SiegelWeilFormula_RD_k_step_comp
import Theorems.hex_69.hex_13.Thm_PositivityTheory_SiegelWeilFormula_RD_k_w_four
import Theorems.hex_57.hex_8e.Thm_PositivityTheory_SiegelWeilFormula_RD_ok_mul
import Theorems.hex_9c.hex_b9.Thm_PositivityTheory_SiegelWeilFormula_RD_ok_of_conj
import Theorems.hex_f3.hex_07.Thm_PositivityTheory_SiegelWeilFormula_RD_ok_of_step
import Theorems.hex_64.hex_64.Thm_PositivityTheory_SiegelWeilFormula_RD_stepM
import Theorems.hex_53.hex_37.Thm_PositivityTheory_SiegelWeilFormula_RD_stepN
import Theorems.hex_66.hex_ba.Thm_PositivityTheory_SiegelWeilFormula_RD_stepW
import Theorems.hex_ef.hex_2e.Thm_PositivityTheory_SiegelWeilFormula_RD_step_comp
import Theorems.hex_99.hex_b7.Thm_PositivityTheory_SiegelWeilFormula_RD_w_four
import Theorems.hex_dd.hex_02.Thm_PositivityTheory_SiegelWeilFormula_SD_k_om_sch
import Theorems.hex_81.hex_1c.Thm_PositivityTheory_SiegelWeilFormula_SD_om_sch
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped Matrix Classical
open NumberField MeasureTheory GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula
theorem _root_.solution (hT : _root_.PositivityTheory.SiegelWeilFormula.TAll_k) (hA : _root_.PositivityTheory.SiegelWeilFormula.SiegelWeilDatumProperties) : _root_.PositivityTheory.SiegelWeilFormula.LocOpEx_k := by
  intro F E _ _ _ _ _ σ d R w
  refine ⟨_, R.isLocOp_of_ok w fun y => ?_⟩
  have hsch := d.om_sch
  obtain ⟨-, ⟨ε, w₀, hw₀, -⟩, -⟩ := hA F E σ d
  obtain ⟨C, s, B, -, hW⟩ := R.stepW w hT hA ε w₀ hw₀
  have okN : ∀ (y : GR d.n) (b : Matrix (Fin d.n) (Fin d.n) ℂ), bᴴ = b → mR y = nU b → R.OkY w y :=
    fun y b hb hy => R.ok_of_step w (R.stepN w hT y b hb hy)
  have okM : ∀ (y : GR d.n) (a : Matrix (Fin d.n) (Fin d.n) ℂ), IsUnit a.det → mR y = Glob.mM a → R.OkY w y := by
    intro y a ha hy
    obtain ⟨c, -, hc⟩ := R.stepM w hT y a ha hy
    exact R.ok_of_step w hc
  have okB : ∀ (y : GR d.n) (c : Matrix (Fin d.n) (Fin d.n) ℂ), cᴴ = c → mR y = Glob.nbar c → R.OkY w y := by
    intro y c hc hy
    obtain ⟨y', x, hx, hy', hrel⟩ := R.nbar_conj' w hw₀ y c hc hy
    have hW3 := R.step_comp w hsch (R.step_comp w hsch hW hW) hW
    exact R.ok_of_conj w hT hW3 hW (R.stepN w hT y' x hx hy') hrel (_root_.PositivityTheory.SiegelWeilFormula.RD_k.w_four hw₀)
  obtain ⟨y1, y2, y3, y4, hy, ⟨t, ht⟩, ⟨c, hc, hc2⟩, ⟨a, ha, ha2⟩, ⟨b, hb, hb2⟩⟩ := PositivityTheory.Rg.Sw.Glob.decomp d.n y
  rw [hy]
  exact R.ok_mul w hsch (R.ok_mul w hsch (R.ok_mul w hsch (okN y1 _ (herm_smul_one' t) ht) (okB y2 c hc hc2))
    (okM y3 a ha ha2)) (okN y4 b hb hb2)
end PositivityTheory.SiegelWeilFormula
