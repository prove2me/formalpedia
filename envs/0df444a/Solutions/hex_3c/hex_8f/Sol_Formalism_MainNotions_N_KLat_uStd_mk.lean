-- Prove2me | solution 1 for Formalism.MainNotions.N.KLat.uStd_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:36:38.791156+00:00
-- url     : https://prove2.me/submissions/5343790a-e772-4537-8993-c9e15acda07c

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLat
open Matrix
open Formalism.NG Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.FIN Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology ReciprocityTheory.Gal
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.MainNotions.N.KLat
theorem _root_.solution (x : n → FractionRing O) :
    uStd (fun a => toKO O (x a)) = Submodule.Quotient.mk x := by
  apply (uStd (O := O) (n := n)).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  funext a
  first
    | rfl
    | exact (Submodule.quotientPi_apply _ _ _).symm
end Formalism.MainNotions.N.KLat
