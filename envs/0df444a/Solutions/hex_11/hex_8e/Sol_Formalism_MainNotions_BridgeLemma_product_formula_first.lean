-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.product_formula_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:18:27.251843+00:00
-- url     : https://prove2.me/submissions/75f7da42-17f3-493f-98e6-6aeacde7261c

import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
import Definitions.hex_6b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmRingIdempotentUnitRatioIdentity
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
import Theorems.hex_b3.hex_b7.Thm_Formalism_MainNotions_BridgeLemma_szf_nrm
import Theorems.hex_c5.hex_fa.Thm_Formalism_MainNotions_BridgeLemma_szf_kaV
import Theorems.hex_f5.hex_ae.Thm_Formalism_MainNotions_BridgeLemma_szf_elem
import Theorems.hex_01.hex_31.Thm_Formalism_MainNotions_BridgeLemma_szf_aaV
import Theorems.hex_e3.hex_de.Thm_Formalism_MainNotions_BridgeLemma_szf_div_prod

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
    (x : D.what₂.Tau → LocalDataRealPlace D) (L : LatticeDataWithDual D) (hL : IsLatGLOB D L) (hba : ∀ v, (x v).b - (x v).a = I)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ D.R.rS + 1) :
    (∏ v, xSz D CA CA N (kaV D (gE D) v) T T' (x v) i) / nrmHalf D (L.aaV i 1) =
      ∏ v, Sz.xHat i CA D.host.ka N I (gg D) (gg D ^ D.R.m * supBe D D.host.ka T T' (x v)
        (if i = 1 then Set.Icc (x v).a1 (x v).b1 else Set.Icc (x v).a (x v).b)) := by
  obtain ⟨e, he⟩ : ∃ e, e + 2 * i + 1 = 2 * D.R.rS + 4 := ⟨2 * D.R.rS + 3 - 2 * i, by omega⟩
  rw [szf_aaV D L hL i 1 e he, szf_nrm D hdd hgn e, szf_div_prod]
  refine Finset.prod_congr rfl (fun v _ => ?_)
  unfold xSz Sz.xHat
  rw [szf_kaV, hba v]
  exact szf_elem D hka CA N T T' I hI (x v) _ (2 * i - 2) e (by omega)
end Formalism.MainNotions.BridgeLemma
