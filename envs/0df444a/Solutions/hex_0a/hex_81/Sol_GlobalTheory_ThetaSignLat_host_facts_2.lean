-- Prove2me | solution 2 for GlobalTheory.ThetaSignLat.host_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:21:21.403613+00:00
-- url     : https://prove2.me/submissions/36996dbb-389e-4835-82e1-8354e487628b

import Mathlib
import Definitions.hex_7f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHermitianFormScaledCoordinateEq
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_bd.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSemicharacterCompletedSelfDualLattice
import Definitions.hex_76.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointFinitePartIsotropicPairing
import Definitions.hex_1c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualLatticeSemicharacterVacuumStatement
import Definitions.hex_14.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdCharFiniteAdeleRationalEqExpTraceStatement
import Definitions.hex_b4.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTraceEqAddStarStatement
import Definitions.hex_5e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHomHermitianTraceFormSelfEqFrameNormSumStatement
import Definitions.hex_b2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePointSignEqThetaLawSemicharacter
import Theorems.hex_55.hex_e3.Thm_Formalism_L2_Host_Frame_sqrtMinusD
import Theorems.hex_2e.hex_ba.Thm_GlobalTheory_FockCompare_RealChart_star_sqrtMinusD
import Theorems.hex_10.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelDataX_xiR_facts
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaSignLat
variable {D : D7}
namespace GlobalTheory.ThetaSignLat
theorem _root_.solution (D : D7) : (Ideal.absNorm D.host.ccK : D.host.E) ≠ 0 ∧ D.host.sqrtMinusD ≠ 0 ∧
    D.host.xi0 * D.host.sqrtMinusD = -1 / (Ideal.absNorm D.host.ccK : D.host.E) ∧ star D.host.xi0 = -D.host.xi0 := by
  obtain ⟨-, hN1, -⟩ := ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelDataX.xiR_facts D
  have hN : Ideal.absNorm D.host.ccK ≠ 0 := by
    intro h0; rw [h0, Nat.cast_zero] at hN1; linarith
  have hN0 : (Ideal.absNorm D.host.ccK : D.host.E) ≠ 0 := by exact_mod_cast hN
  have hsq := D.host.sqd_sq
  have hs0 : D.host.sqrtMinusD ≠ 0 := by
    intro h0
    have hd0 : D.host.d ≠ 0 := by
      intro h; have := D.host.hyp.2.2.2.1; rw [h] at this; norm_num at this
    have e : (D.host.d : D.host.E) = 0 := by
      have h' : D.host.sqrtMinusD ^ 2 = -(D.host.d : D.host.E) := hsq
      rw [h0] at h'
      linear_combination h'
    exact hd0 (by exact_mod_cast e)
  refine ⟨hN0, hs0, ?_, ?_⟩
  · show -1 / ((Ideal.absNorm D.host.ccK : D.host.E) * D.host.sqrtMinusD) * D.host.sqrtMinusD = _
    field_simp
  · show star (-1 / ((Ideal.absNorm D.host.ccK : D.host.E) * D.host.sqrtMinusD)) =
      -(-1 / ((Ideal.absNorm D.host.ccK : D.host.E) * D.host.sqrtMinusD))
    rw [star_div₀, star_neg, star_one, star_mul', star_natCast, GlobalTheory.FockCompare.RealChart.star_sqrtMinusD]
    field_simp
end GlobalTheory.ThetaSignLat
