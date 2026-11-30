-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.adelic_regular_rep_unitary_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:27:21.366889+00:00
-- url     : https://prove2.me/submissions/4ea4a364-c3e6-49f0-9169-eb1d56c112a6

import Definitions.hex_84.hex_4c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RegularRepAlgebraicMeasurableContinuous
import Definitions.hex_aa.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrdStronglyMeasurable
import Definitions.hex_32.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_UnitaryRepUnimodularOfFiniteVolume
import Theorems.hex_5b.hex_02.Thm_Formalism_MainNotions_LeviCoordinates_automorphic_L2_secondCountable
import Theorems.hex_80.hex_e7.Thm_Formalism_MainNotions_LeviCoordinates_regular_rep_coeff_measurable
import Theorems.hex_f4.hex_5e.Thm_Formalism_MainNotions_LeviCoordinates_rightRegular_isometric_multiplicative
import Theorems.hex_e9.hex_80.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_left
import Theorems.hex_ba.hex_4a.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_locFin
import Theorems.hex_4f.hex_fe.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_openPos
import Theorems.hex_9f.hex_10.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_sigmaFinite
import Theorems.hex_e0.hex_29.Thm_Formalism_MainNotions_LeviCoordinates_rr_secondCountable
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_5f.hex_fb.Thm_P2M_Formalism_MainNotions_LeviCoordinates_rr_cont_of_meas__7f7a0ab542ce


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
open MeasureTheory NumberField Set Topology
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) (hd : RegData X) (hu : UnimodA X) (hl : LocFinF X) : RepA X := by
  have hH : X.μf.IsHaarMeasure := hd.1
  have : SecondCountableTopology X.I.Gf := rr_secondCountable X.I X.μf
  have : SecondCountableTopology X.L2 := automorphic_L2_secondCountable X
  have : (X.I.muA X.μf).IsMulLeftInvariant := rr_muA_left X.I X.μf
  have : SigmaFinite (X.I.muA X.μf) := rr_muA_sigmaFinite X.I X.μf
  have : IsLocallyFiniteMeasure (X.I.muA X.μf) := rr_muA_locFin X hl
  have : (X.I.muA X.μf).IsOpenPosMeasure := rr_muA_openPos X
  have hne : X.I.muA X.μf ≠ 0 := fun h0 =>
    isOpen_univ.measure_ne_zero (X.I.muA X.μf) (univ_nonempty (α := X.I.GA))
      (by rw [h0, Measure.coe_zero, Pi.zero_apply])
  obtain ⟨h1, h2, h3⟩ := rightRegular_isometric_multiplicative X hd hu
  exact ⟨h1, h2, h3, fun F => rr_cont_of_meas' (μ := X.I.muA X.μf) hne h1 h2 h3 (regular_rep_coeff_measurable X hd hu) F⟩
end Formalism.MainNotions.LeviCoordinates
