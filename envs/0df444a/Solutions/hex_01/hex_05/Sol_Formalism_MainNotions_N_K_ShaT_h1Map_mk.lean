-- Prove2me | solution 1 for Formalism.MainNotions.N.K.ShaT.h1Map_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:48:34.351152+00:00
-- url     : https://prove2.me/submissions/8937fe83-b7b0-4752-a349-4ee62185b539

import Definitions.hex_d3.hex_3f.Def_Formalism_AdmissibleDesigns_BlockTwistedCyclotomic
import Definitions.hex_a3.hex_60.Def_Formalism_AdmissibleDesigns_SmulEval
import Definitions.hex_8e.hex_ff.Def_Formalism_AdmissibleDesigns_H1MapMemLcH1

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
open Finset Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.ShaT
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.MainNotions.N.K.QS Formalism.RepresentationBoundsCohomology.FIN
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
variable {R G M M' : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  (ρ : Representation R G M) (ρ' : Representation R G M') (φ : M →ₗ[R] M')
  (hφ : ∀ g m, φ (ρ g m) = ρ' g (φ m))
namespace Formalism.MainNotions.N.K.ShaT
theorem _root_.solution (c : coZ1s ρ) :
    h1Map ρ ρ' φ hφ (Submodule.Quotient.mk c) = Submodule.Quotient.mk (continuousCocycleMap ρ ρ' φ hφ c) := rfl
end Formalism.MainNotions.N.K.ShaT
