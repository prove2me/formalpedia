-- Prove2me | solution 1 for GlobalTheory.Mum.CanonFam.base_of_isCN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T05:02:48.799639+00:00
-- url     : https://prove2.me/submissions/f9aec148-1818-4058-bafe-c3e7d6b59066

import Mathlib
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_00.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinementIsFactorBaseChangeCanonicalMumfordFamiStatement
import Definitions.hex_0e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentImageUniformisedByFactorDataStatement
import Definitions.hex_c0.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalMumfordFamilyUniformisesRefinements

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.CanonFam
namespace GlobalTheory.Mum.CanonFam
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] (h : IsCN R) : Base R :=
  ⟨⟨h.1, inferInstance, h.2.1, h.2.2.1⟩, h.2.2.2⟩
end GlobalTheory.Mum.CanonFam
