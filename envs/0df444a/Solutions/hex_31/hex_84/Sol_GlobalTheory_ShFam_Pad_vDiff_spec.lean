-- Prove2me | solution 1 for GlobalTheory.ShFam.Pad.vDiff_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:13:54.411735+00:00
-- url     : https://prove2.me/submissions/ca174dd7-11e2-4990-bbef-8dc185da213d

import Mathlib
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_7c.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_PadicValNatAbsNormEqZero
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicityDifferentEq
import Theorems.hex_78.hex_44.Thm_GlobalTheory_ShFam_Pad_multiplicity_different_eq
import Theorems.hex_f1.hex_a7.Thm_Formalism_FrobeniusOrbits_hostE_isGalois
import Theorems.hex_61.hex_7d.Thm_Formalism_HC_HostAx_hostE_isGalois
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad
namespace GlobalTheory.ShFam.Pad
theorem _root_.solution (D : D7) (p : ℕ) : 0 ≤ vDiff D.host.E p ∧ (DV.UnramE D p → vDiff D.host.E p = 0) ∧
    (p.Prime → ∀ w : HeightOneSpectrum (𝓞 D.host.E), (p : 𝓞 D.host.E) ∈ w.asIdeal →
      (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.host.E)) : ℝ) = (eWL D.host.E w : ℝ) * vDiff D.host.E p) := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), fun h => ?_, fun hp w hw => ?_⟩
  · rw [vDiff, padicValNat.eq_zero_of_not_dvd h, Nat.cast_zero, zero_div]
  · haveI : IsGalois ℚ D.host.E := D.host.hostE_isGalois
    exact multiplicity_different_eq _ hp w hw
end GlobalTheory.ShFam.Pad
