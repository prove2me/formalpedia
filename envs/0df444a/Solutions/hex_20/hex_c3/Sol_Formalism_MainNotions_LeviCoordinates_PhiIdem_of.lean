-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.PhiIdem_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:43:55.464164+00:00
-- url     : https://prove2.me/submissions/3b7912a1-6ff8-4832-970a-b10e8c36515f

import Definitions.hex_bf.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfL2UnfoldIdempotent
import Definitions.hex_3e.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrkaMeasKabRight
import Definitions.hex_05.hex_53.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrkbLeOneAddSq
import Definitions.hex_18.hex_ad.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrkpCoefCont
import Definitions.hex_64.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfAbsoluteConvergence
import Theorems.hex_4b.hex_9d.Thm_Formalism_MainNotions_LeviCoordinates_rrk_phi_idem
import Theorems.hex_c7.hex_2c.Thm_Formalism_MainNotions_LeviCoordinates_rrk_phi_meas
import Theorems.hex_c7.hex_7c.Thm_Formalism_MainNotions_LeviCoordinates_rrk_phi_star
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set TopologicalSpace
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hloc : LocalProjectorRealPlace D) (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) (h1 : X.GapAboveThreeHalvesPower) :
    PhiIdem X :=
  ⟨rrk_phi_meas X hX, rrk_phi_star D hloc X hX h1, rrk_phi_idem D hloc X hX h1⟩
end Formalism.MainNotions.LeviCoordinates
