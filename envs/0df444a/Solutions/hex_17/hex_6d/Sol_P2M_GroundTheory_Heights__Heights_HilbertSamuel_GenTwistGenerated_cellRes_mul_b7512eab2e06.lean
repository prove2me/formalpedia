-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cellRes_mul_b7512eab2e06
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:19:27.835589+00:00
-- url     : https://prove2.me/submissions/a083107e-790a-43bb-9a29-98c6fabe0791

import Mathlib
import Definitions.hex_e9.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAmpleOfGenTwist
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Theorems.hex_d5.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cellRes_mk_8366d4b2abcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenTwistGenerated
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {V : Ideal (MRingOver S ι)}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenTwistGenerated
theorem _root_.solution {J I : ∀ k, Finset (ι k)} (x y : LocalizedModule (KH.cellMon S J) (MRingOver S ι ⧸ V)) :
    KH.cellRes S (MRingOver S ι ⧸ V) J I (x * y) =
      KH.cellRes S (MRingOver S ι ⧸ V) J I x * KH.cellRes S (MRingOver S ι ⧸ V) J I y := by
  by_cases h : KH.cellMon S J ≤ KH.cellMon S I
  · induction x using LocalizedModule.induction_on with
    | h m t =>
      induction y using LocalizedModule.induction_on with
      | h m' t' =>
        rw [LocalizedModule.mk_mul_mk, cellRes_mk h, cellRes_mk h, cellRes_mk h, LocalizedModule.mk_mul_mk]
        rfl
  · unfold KH.cellRes
    rw [dif_neg h]
    exact (zero_mul (0 : LocalizedModule (KH.cellMon S I) (MRingOver S ι ⧸ V))).symm
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenTwistGenerated
