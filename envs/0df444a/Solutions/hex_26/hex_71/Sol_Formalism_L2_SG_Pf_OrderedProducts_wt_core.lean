-- Prove2me | solution 1 for Formalism.L2.SG.Pf.OrderedProducts.wt_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:24:03.044588+00:00
-- url     : https://prove2.me/submissions/de346942-66e3-4734-8e51-2136cd0bbabf

import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_cc.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUse
import Definitions.hex_ce.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBTies
import Theorems.hex_9f.hex_4b.Thm_Formalism_L2_SG_Pf_OrderedProducts_one_le_rd
import Theorems.hex_f6.hex_d5.Thm_Formalism_L2_SG_Pf_OrderedProducts_nPt_eq
import Theorems.hex_29.hex_51.Thm_Formalism_L2_SG_Pf_OrderedProducts_ng_le
import Theorems.hex_99.hex_9e.Thm_Formalism_L2_SG_Pf_OrderedProducts_nPt_nonneg
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_d0.hex_b8.Thm_Formalism_MainNotions_BesselShellMomentBounds_wPt_eq
import Theorems.hex_01.hex_40.Thm_Formalism_MainNotions_BesselShellMomentBounds_wPt_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.OrderedProducts
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.BesselShellMomentBounds Formalism.L2.SG.RowsConc Formalism.FourierDecayAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.L2.SG.Pf.OrderedProducts
theorem _root_.solution (T T' A : ℕ) (w : Point D.host.E (D.R.rS + 1)) (hG : ∀ v, 0 < Gpt (T : ℝ) (T' : ℝ) (ptLoc D v w)) :
    Formalism.HermitianLatticeCounting.ExpansionTerms.blockMinorWeight (toPts w) * nPt D.host.rdE D.R.k (T * T') (toPts w) *
              (NGPt D.host.rdE (T * T') (toPts w) * NDPt D.host.rdE (toPts w)) ^ (A * (D.R.rS + 1) ^ 2) ≤
      1 * (wPt D w * ptWeightG D (rhoReal D) T T' w.1 *
        normWt D T T' w ^ ((A : ℝ) * ((D.R.rS : ℝ) + 1) ^ 2)) := by
  have hrd0 : 0 ≤ D.host.rdE := zero_le_one.trans (one_le_rd D)
  have hW : 0 ≤ wPt D w * ptWeightG D (rhoReal D) T T' w.1 :=
    mul_nonneg (wPt_pos D w).le (by rw [← nPt_eq D T T' w hG]; exact nPt_nonneg D _ _ _)
  have h0 : 0 ≤ NGPt D.host.rdE (T * T') (toPts w) * NDPt D.host.rdE (toPts w) := by
    unfold NGPt NDPt
    exact mul_nonneg (Finset.prod_nonneg fun p _ => mul_nonneg (inv_nonneg.2 (pow_nonneg hrd0 _)) (apply_nonneg p _))
      (Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun p _ =>
        mul_nonneg (inv_nonneg.2 (pow_nonneg hrd0 _)) (sq_nonneg _))
  rw [one_mul, show Formalism.HermitianLatticeCounting.ExpansionTerms.blockMinorWeight (toPts w) = wPt D w from (wPt_eq D w).symm, nPt_eq D T T' w hG,
    show ((A : ℝ) * ((D.R.rS : ℝ) + 1) ^ 2) = ((A * (D.R.rS + 1) ^ 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (ng_le D T T' w) _) hW
end Formalism.L2.SG.Pf.OrderedProducts
