-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.product_formula_second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:18:30.336304+00:00
-- url     : https://prove2.me/submissions/8f81f2b4-9bdc-475c-92be-a0d829ef7b48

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
import Theorems.hex_6b.hex_03.Thm_Formalism_MainNotions_BridgeLemma_szf_aaP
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
    (i s : ℕ) (hi1 : 1 ≤ i) (hs : 2 ≤ s) (his : i - 1 + s ≤ D.R.rS + 1) :
    (∏ v, LamSz D CA CA N (kaV D (gE D) v) T T' (x v) i s) /
        min (nrmHalf D (L.aaV i s)) (nrmHalf D (L.aaP i (s - 1))) =
      ∏ v, Sz.lamHat i s CA D.host.ka N I (gg D) (gg D ^ D.R.m * supBe D D.host.ka T T' (x v)
        (Set.Icc (x v).a (x v).b)) := by
  obtain ⟨e, he⟩ : ∃ e, e + 2 * i + s = 2 * D.R.rS + 4 := ⟨2 * D.R.rS + 4 - 2 * i - s, by omega⟩
  rw [szf_aaV D L hL i s e he, szf_aaP D L hL i (s - 1) e (by omega), min_self, szf_nrm D hdd hgn e, szf_div_prod]
  refine Finset.prod_congr rfl (fun v _ => ?_)
  unfold LamSz Sz.lamHat
  rw [szf_kaV, hba v]
  exact szf_elem D hka CA N T T' I hI (x v) _ (2 * (i - 1) + s - 1) e (by omega)
end Formalism.MainNotions.BridgeLemma
