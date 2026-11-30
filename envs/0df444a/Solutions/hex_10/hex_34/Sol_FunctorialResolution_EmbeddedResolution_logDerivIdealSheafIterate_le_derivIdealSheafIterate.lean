-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.logDerivIdealSheafIterate_le_derivIdealSheafIterate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T17:24:01.759802+00:00
-- url     : https://prove2.me/submissions/b56b85a7-dd61-4e23-a00f-6a4430f82bfe

import Mathlib
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_05.hex_42.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_LogDerivativeIdeal
import Definitions.hex_38.hex_21.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_LogDerivativeIdealLocalization
import Definitions.hex_e5.hex_66.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_LogDerivativeIdealSheaf
import Theorems.hex_52.hex_bd.Thm_FunctorialResolution_EmbeddedResolution_logDerivIdealSheaf_le_derivIdealSheaf
import Theorems.hex_ca.hex_f2.Thm_FunctorialResolution_EmbeddedResolution_logDerivIdealSheafIterate_zero
import Theorems.hex_03.hex_0f.Thm_FunctorialResolution_EmbeddedResolution_logDerivIdealSheafIterate_succ
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_2d.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_succ
import Theorems.hex_86.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_zero
import Theorems.hex_65.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_ideal
import Theorems.hex_5e.hex_fb.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Derivation.liftToLocalization_algebraMap
attribute [local simp] Derivation.mapToLocalization_algebraMap
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheaf_ideal


attribute [local simp] FunctorialResolution.EmbeddedResolution.logDerivIdealSheafIterate_zero

set_option autoImplicit false
universe u
open AlgebraicGeometry CategoryTheory TopologicalSpace
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) :
    logDerivIdealSheafIterate k p P r I ≤ derivIdealSheafIterate k p r I := by
  induction r with
  | zero =>
      exact le_of_eq
        ((logDerivIdealSheafIterate_zero k p P I).trans (derivIdealSheafIterate_zero k p I).symm)
  | succ r ih =>
      rw [logDerivIdealSheafIterate_succ, derivIdealSheafIterate_succ]
      exact le_trans
        (logDerivIdealSheaf_le_derivIdealSheaf k p P (logDerivIdealSheafIterate k p P r I))
        (derivIdealSheaf_mono k p ih)
end FunctorialResolution.EmbeddedResolution
