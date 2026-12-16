-- Prove2me | solution 1 for GlobalTheory.Mum.SecEmb.ThetaPt.isLocalHom_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T07:33:43.736167+00:00
-- url     : https://prove2.me/submissions/3e406c43-88bf-44ba-be13-0f86cfee6771

import Mathlib
import Definitions.hex_9b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupNonzeroLocusEmbH
import Definitions.hex_20.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToProjSecPullOfSval
import Definitions.hex_e0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppTopBijectiveAndSurjectiveNormalDomain
import Definitions.hex_19.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedFibrePt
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
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.SecEmb GlobalTheory.Mum.SecEmb.ThetaPt
theorem _root_.solution {W W' : Type} [CommRing W] [IsLocalRing W] [CommRing W'] [IsLocalRing W']
    (io : W →+* W') (hf : io.Finite) : IsLocalHom io := by
  have hint : io.IsIntegral := by
    first
    | exact hf.to_isIntegral
    | exact RingHom.IsIntegral.of_finite hf
    | exact hf.isIntegral
  haveI : Nontrivial (W ⧸ RingHom.ker io) := Ideal.Quotient.nontrivial_iff.mpr (RingHom.ker_ne_top io)
  haveI : IsLocalHom (Ideal.Quotient.mk (RingHom.ker io)) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  haveI : IsLocalRing (W ⧸ RingHom.ker io) :=
    IsLocalRing.of_surjective (Ideal.Quotient.mk (RingHom.ker io)) Ideal.Quotient.mk_surjective
  haveI : IsLocalHom io.kerLift := RingHom.IsIntegral.isLocalHom hint.kerLift (RingHom.kerLift_injective io)
  have e : io = io.kerLift.comp (Ideal.Quotient.mk (RingHom.ker io)) := by ext; simp
  rw [e]
  infer_instance
