-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.smooth_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:12:56.411059+00:00
-- url     : https://prove2.me/submissions/850467b6-805d-40cf-af3b-6cf36b74ab52

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Mx k r → (H →L[ℂ] H)}
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution {v w : H} (hv : IsSmoothVec (k := k) (r := r) σ v) (hw : IsSmoothVec (k := k) (r := r) σ w) :
    IsSmoothVec (k := k) (r := r) σ (v + w) := by
  intro g₀ hg₀
  obtain ⟨U1, F1, hU1, h1, hF1, e1⟩ := hv g₀ hg₀
  obtain ⟨U2, F2, hU2, h2, hF2, e2⟩ := hw g₀ hg₀
  refine ⟨U1 ∩ U2, fun g => F1 g + F2 g, hU1.inter hU2, ⟨h1, h2⟩,
    (hF1.mono Set.inter_subset_left).add (hF2.mono Set.inter_subset_right), fun g hg hgH => ?_⟩
  show σ g (v + w) = F1 g + F2 g
  rw [map_add]
  exact congrArg₂ (· + ·) (e1 g hg.1 hgH) (e2 g hg.2 hgH)
end Formalism.MainNotions.LowestKTypeMultiplicity
