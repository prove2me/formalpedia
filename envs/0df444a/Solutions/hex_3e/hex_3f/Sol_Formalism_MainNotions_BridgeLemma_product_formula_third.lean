-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.product_formula_third
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:05:31.337047+00:00
-- url     : https://prove2.me/submissions/0e9fb622-77ad-4261-bfc1-ab16bbbddea1

import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
import Definitions.hex_6b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmRingIdempotentUnitRatioIdentity
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
import Theorems.hex_6d.hex_4f.Thm_Formalism_MainNotions_BridgeLemma_szf_algP
import Theorems.hex_e0.hex_67.Thm_Formalism_MainNotions_BridgeLemma_szf_supBe
import Theorems.hex_34.hex_41.Thm_Formalism_MainNotions_BridgeLemma_szf_gg_pos
import Theorems.hex_b3.hex_b7.Thm_Formalism_MainNotions_BridgeLemma_szf_nrm
import Theorems.hex_c5.hex_fa.Thm_Formalism_MainNotions_BridgeLemma_szf_kaV
import Theorems.hex_6b.hex_03.Thm_Formalism_MainNotions_BridgeLemma_szf_aaP
import Theorems.hex_e3.hex_de.Thm_Formalism_MainNotions_BridgeLemma_szf_div_prod
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_dc.hex_31.Thm_Formalism_MainNotions_BridgeLemma_m_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_e5.hex_32.Thm_Formalism_MainNotions_S_rdE_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open scoped nonZeroDivisors NumberField
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (hdd : SzfNormDD D) (hgn : SzfNormG D) (hka : 0 < D.host.ka) (CA N T T' I : ℝ) (hI : 0 < I)
    (hTT : 0 < T * T')
    (x : D.what₂.Tau → LocalDataRealPlace D) (L : LatticeDataWithDual D) (hL : IsLatGLOB D L) (hba : ∀ v, (x v).b - (x v).a = I)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ D.R.rS) :
    (∏ v, LamPSz D CA CA N (kaV D (gE D) v) T T' (x v) i) / nrmHalf D (L.aaP i (D.R.rS + 2 - i)) =
      ∏ v, Sz.lamPrimeHat i CA D.host.ka N I (gg D) (gg D ^ D.R.m * supBe D D.host.ka T T' (x v)
        (Set.Icc (x v).a (x v).b)) (T * T') := by
  have hrd := rdE_pos D
  have hg := szf_gg_pos D
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, e + j + 1 = D.R.rS + 1 := ⟨D.R.rS - j, by omega⟩
  rw [szf_aaP D L hL (j + 1) (D.R.rS + 2 - (j + 1)) e (by omega), szf_nrm D hdd hgn e, szf_div_prod]
  refine Finset.prod_congr rfl (fun v _ => ?_)
  unfold LamPSz Sz.lamPrimeHat
  rw [szf_kaV, hba v, show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1 - 1) = 2 * j by omega,
    show 2 * (j + 1) - 2 = 2 * j by omega, mul_comm (Real.sqrt _),
    ← Real.sqrt_sq (show 0 ≤ D.host.rdE ^ e * gg D by positivity), ← Real.sqrt_mul (by positivity)]
  congr 1
  rw [szf_supBe D _ T T' (x v) _ (show 0 < D.host.ka * D.host.rdE / gg D by positivity),
    szf_supBe D _ T T' (x v) _ hka, m_eq D,
    show (Real.sqrt (T * T'))⁻¹ = (T * T') ^ (-(1 / 2 : ℝ)) by rw [Real.sqrt_eq_rpow, Real.rpow_neg hTT.le]]
  exact szf_algP _ _ _ CA _ N I _ j e _ hka hrd hg hI (by omega)
end Formalism.MainNotions.BridgeLemma
