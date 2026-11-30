-- Prove2me | solution 1 for GroundTheory.ProfCoh.cochainsMapAlong_mk_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:33:12.262194+00:00
-- url     : https://prove2.me/submissions/63e1409e-7020-4560-8fcb-b91dfc05d279

import Mathlib
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_52.hex_4f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_TransgressionLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G] (A : Rep.{u} k G) [IsDiscreteRep A]
  (N : Subgroup G) [N.Normal]
variable {A N} {x : N → A} {y : G → A}
variable (A N)
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) :
    Function.Injective ((cochainsMapAlong (A := A.quotientToInvariants N) (B := A)
      (QuotientGroup.mk' N) (continuous_quotientGroup_mk' N)
      (Rep.ofHom (A.ρ.quotientToInvariants_lift N))).f n).hom := by
  intro w w' h
  apply Subtype.ext
  funext c
  have := congrFun (congrArg Subtype.val h) fun i => (c i).out
  have hc : (⇑(QuotientGroup.mk' N) ∘ fun i => (c i).out) = c :=
    funext fun i => QuotientGroup.out_eq' (c i)
  change ((w.1 (⇑(QuotientGroup.mk' N) ∘ fun i => (c i).out)) : A) =
    ((w'.1 (⇑(QuotientGroup.mk' N) ∘ fun i => (c i).out)) : A) at this
  rw [hc] at this
  exact Subtype.ext this
end GroundTheory.ProfCoh
