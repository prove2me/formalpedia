-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.restBlockForm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:15:12.266154+00:00
-- url     : https://prove2.me/submissions/d5083c01-374b-4576-9ab8-adc9bd43ddbb

import Definitions.hex_8e.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_MemIntPolOfCoeff
import Definitions.hex_b0.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockMonomial
import Definitions.hex_bf.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SatBlock
import Definitions.hex_7b.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CharZeroOfW
import Definitions.hex_87.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SymVarInlFst
import Definitions.hex_2a.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LeadingExponentHomogeneous
import Definitions.hex_fe.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_GTheta
import Definitions.hex_c0.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BlockForm
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_2d.hex_24.Thm_Formalism_GM_GammaExpansion_IsPD_mono
import Theorems.hex_ba.hex_18.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_mono
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_30.hex_f2.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_and
import Theorems.hex_72.hex_26.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_mono
import Theorems.hex_9c.hex_29.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_of_explicit
import Theorems.hex_4b.hex_0e.Thm_Formalism_MainNotions_ColumnSystems_Pf_blockFormAt_of
import Theorems.hex_55.hex_ab.Thm_Formalism_MainNotions_ColumnSystems_Pf_dvdAt
import Theorems.hex_fa.hex_ff.Thm_Formalism_MainNotions_ColumnSystems_Pf_eigAt
import Theorems.hex_10.hex_15.Thm_Formalism_MainNotions_ColumnSystems_Pf_factAt_of
import Theorems.hex_03.hex_4d.Thm_Formalism_MainNotions_ColumnSystems_Pf_gThetaAt
import Theorems.hex_ec.hex_ce.Thm_Formalism_MainNotions_ColumnSystems_Pf_homAt
import Theorems.hex_e7.hex_f0.Thm_Formalism_MainNotions_ColumnSystems_Pf_ioFockAt
import Theorems.hex_69.hex_b0.Thm_Formalism_MainNotions_ColumnSystems_Pf_kapAt_of
import Theorems.hex_b4.hex_2a.Thm_Formalism_MainNotions_ColumnSystems_Pf_satAt
import Theorems.hex_f9.hex_fa.Thm_Formalism_MainNotions_ColumnSystems_Pf_thr_std


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {D : Formalism.BasicNotions.D7} (h52 : Formalism.MainNotions.CovariantDegrees.FactorialUnitDecomposition D) (hK : RestKapNum) : RestBlockForm := by
  have h17 : TransportedAlt fun _ _ _ _ _ _ _ _ Cm _ => (17 : ℝ) ≤ Cm :=
    TransportedAlt.of_explicit (fun _ => 1) (fun _ _ => 17) (fun _ _ _ _ _ => 1)
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ => h
  refine TransportedAlt.mono ?_ ((thr_std.and h17).and hK)
  rintro C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc ⟨⟨⟨_, hstd⟩, hCm⟩, hKa⟩
  exact blockFormAt_of hCm hstd ioFockAt eigAt (homAt _ _ _ _ _ _ _ _ _) dvdAt satAt (gThetaAt D)
    (factAt_of h52 (kapAt_of hKa))
end Formalism.MainNotions.ColumnSystems.Pf
