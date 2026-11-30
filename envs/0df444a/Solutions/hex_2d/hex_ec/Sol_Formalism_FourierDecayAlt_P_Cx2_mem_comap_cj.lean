-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Cx2.mem_comap_cj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T16:41:55.167181+00:00
-- url     : https://prove2.me/submissions/6105ebd2-c875-4c35-a56c-b63b9584722a

import Definitions.hex_a7.hex_dc.Def_Formalism_HermitianCurvature_StatementC
import Definitions.hex_61.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroEstimateProduct
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_da.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalisationScaledIdealMemIff
import Definitions.hex_15.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwistedIsRealOrderLattice
import Definitions.hex_b3.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstNormRealNonneg
import Theorems.hex_dd.hex_20.Thm_Formalism_FourierDecayAlt_P_Cx2_cj_apply
import Theorems.hex_ba.hex_47.Thm_Formalism_FourierDecayAlt_P_Cx2_cj_cemb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Finset Filter Topology Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C NumberField MeasureTheory
open scoped ComplexOrder ComplexConjugate RealInnerProductSpace
noncomputable section
open Formalism.FourierDecayAlt.P.Cx2
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {Wp Wq : InfinitePlace E → Type} [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.FourierDecayAlt.P.Cx2
theorem _root_.solution (S : HidaSetting E Wp Wq) (L : Submodule ℤ E) (x : J.CV E) :
    x ∈ ZLattice.comap ℝ (J.eLat E L 1) (cj S).toLinearEquiv.toLinearMap ↔
      ∃ t ∈ L, ∀ v, x (S.pl v) = S.σ v t := by
  have hinv : ∀ c : J.CV E, cj S (cj S c) = c := by
    intro c
    ext w
    obtain ⟨v, rfl⟩ := S.pl.surjective w
    by_cases h : S.σ v = (S.pl v).embedding
    · rw [(cj_apply S _ v).1 h, (cj_apply S _ v).1 h]
    · rw [(cj_apply S _ v).2 h, (cj_apply S _ v).2 h, Complex.conj_conj]
  have hs : ∀ t : E, (J.semb E 1).toIntLinearMap t = J.cemb E t := fun t => by
    simp [J.semb]
  change cj S x ∈ J.eLat E L 1 ↔ _
  simp only [J.eLat, Submodule.mem_map, hs]
  constructor
  · rintro ⟨t, ht, he⟩
    refine ⟨t, ht, fun v => ?_⟩
    rw [← hinv x, ← he, cj_cemb]
  · rintro ⟨t, ht, he⟩
    refine ⟨t, ht, ?_⟩
    rw [← hinv (J.cemb E t)]
    congr 1
    ext w
    obtain ⟨v, rfl⟩ := S.pl.surjective w
    rw [cj_cemb, he]
end Formalism.FourierDecayAlt.P.Cx2
